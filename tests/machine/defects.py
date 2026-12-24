"""Plant wrong rules in the symbolic executor and require its soundness proof to fail.

Run from the repository root in the pinned shell after `make proof`:

    python3 -B tests/machine/defects.py [--list] [--jobs N] [NAME ...]

Each defect changes one place of a file in AsIf/Machine. The files of the core are then compiled in
order in a private directory, with links to the built modules that they import. The checkout is not
changed. A defect counts as found only if the first error is in the proof of the theorem named here,
which is the one about the changed rule. An error in the changed file itself does not count, because
then no proof has seen the rule.

The first error also decides what the failure is worth:

    found     the proof does not go through with the changed rule
    mentions  the proof names a constant, a field or a case that is gone with the change. The rule
              is needed as it is, but nobody should count this as a wrong rule that was refused
    limit     Lean gave up at a limit of steps, depth, memory or the size of a number. This says
              nothing about the rule. It is not found, and the status is 1

Before the defects the script runs a made-up case: a true theorem whose proof gets no recursion
depth. It has to end as `limit`, and without that rule it would have counted as found.

This shows that the proofs need the rules as they are. That a changed rule is wrong is the reason
given with it, which nothing checks.
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import NamedTuple

from bytes import GIVEN_UP

ROOT = Path(__file__).resolve().parents[2]
BUILT = ROOT / ".lake/build/lib/lean"
CORE = [
    "Basic",
    "Memory",
    "Heap",
    "Sym",
    "Sem",
    "Contract",
    "Function",
    "Transforms",
    "Sound/Base",
    "Sound/ValueOps",
    "Sound/Value",
    "Sound/Memory",
    "Sound/Run",
    "Sound/Function",
    "Segment",
]
ERROR = re.compile(r"^\S+\.lean:\d+:\d+: error.*(?:\n(?!\S+\.lean:).*)*", re.MULTILINE)

MENTIONS = re.compile(
    r"unknown (?:constant|identifier)|invalid field|invalid projection|missing cases",
    re.IGNORECASE,
)


class Defect(NamedTuple):
    name: str
    file: str  # or files, with a "+", for a rule that a proof repeats
    old: str
    new: str
    found: str  # the theorem whose proof fails first, as FILE:NAME
    why: str  # what is wrong with the rule


DEFECTS = [
    Defect(
        "carry-one-bit",
        "Sym",
        ".carry => cond (Nat.ble c.bits 1) 1 2",
        ".carry => 1",
        "Sound/Value:tr_sound",
        "three large words carry 2",
    ),
    Defect(
        "shift-not-reduced",
        "Sym",
        "some (a % 2^64 / 2^(b % 64))",
        "some (a / 2^(b % 64))",
        "Sound/Value:Bi.fold_sound",
        "a constant stands for its value modulo 2^64",
    ),
    Defect(
        "select-not-reduced",
        "Sym",
        "| .const n => cond (Nat.beq (n % 2^64) 0) (k c st) (k b st)",
        "| .const n => cond (Nat.beq n 0) (k c st) (k b st)",
        "Sound/Value:tr_sound",
        "the constant 2^64 is zero",
    ),
    Defect(
        "low-33-bits",
        "Sym",
        "Nat.ble w 32\n",
        "Nat.ble w 33\n",
        "Sound/ValueOps:Un.low_eq",
        "bit 32 is not in the low half",
    ),
    Defect(
        "join-is-half",
        "Sym",
        "  | .half, .s | .s, .half | .s, .s => some .s\n",
        "  | .half, .s | .s, .half | .s, .s => some .half\n",
        "Sound/Value:Tag.join_same",
        "a binary32 NaN has open bits",
    ),
    Defect(
        "nan-bits-free",
        "Sym",
        "| _, .d => .need (.num64 a.val) (k { a with tag := .word } st)",
        "| _, .d => k { a with tag := .word } st",
        "Sound/Value:take_sound",
        "the bits of a NaN are open",
    ),
    Defect(
        "nan-half-free",
        "Sym",
        "| .half, .s => .need (.num32 a.val) (k { a with tag := .half } st)",
        "| .half, .s => k { a with tag := .half } st",
        "Sound/Value:take_sound",
        "the bits of a NaN are open",
    ),
    Defect(
        "negated-is-short",
        "Sym",
        "fresh st (.un .dneg v) .word 64 k",
        "fresh st (.un .dneg v) .word 63 k",
        "Sound/Value:un_sound",
        "the highest bit of -x can be set",
    ),
    Defect(
        "absolute-keeps-sign",
        "Sym",
        "fresh st (.bi .and v (.const (2^31-1)))",
        "fresh st (.bi .and v (.const (2^32-1)))",
        "Sound/Value:un_sound",
        "the mask leaves the sign",
    ),
    Defect(
        "half-is-word",
        "Sym",
        "| .d, .d | .half, .half | .s, .half",
        "| .d, .d | .word, .half | .half, .half | .s, .half",
        "Sound/Value:take_sound",
        "the high half is open",
    ),
    Defect(
        "any-is-equal",
        "Sym",
        "| _, u => .any st.next (some (u, a.val))",
        "| _, _ => .any st.next (some (.word, a.val))",
        "Sound/Value:take_sound",
        "the register is related to the value, not equal",
    ),
    Defect(
        "constant-with-tag",
        "Sym",
        "  | .word, .const n => Nat.beq (n % 2^w) c",
        "  | _, .const n => Nat.beq (n % 2^w) c",
        "Sound/Value:SV.is_sound",
        "of a half only the low bits are zero",
    ),
    Defect(
        "times-zero",
        "Sym",
        "  | .add | .sub | .or | .xor | .shl | .shr | .sar => true",
        "  | .add | .sub | .or | .xor | .shl | .shr | .sar | .mul => true",
        "Sound/Value:Bi.zeroR_sound",
        "x * 0 is 0",
    ),
    Defect(
        "zero-minus",
        "Sym",
        "  | .add | .or | .xor => true",
        "  | .add | .or | .xor | .sub => true",
        "Sound/Value:Bi.zeroL_sound",
        "0 - x is not x",
    ),
    Defect(
        "and-negates",
        "Sym",
        "(some .sabs) none",
        "(some .sneg) none",
        "Sound/Value:signs_sound",
        "clearing the sign is not changing it",
    ),
    Defect(
        "or-cancels",
        "Sym",
        "  | .xor | .sub => Exp.twin a b",
        "  | .xor | .sub | .or => Exp.twin a b",
        "Sound/Value:cancels_sound",
        "x or x is x",
    ),
    Defect(
        "twins-of-two-widths",
        "Sym",
        "Nat.beq v w && Nat.beq r q",
        "(Nat.beq v w || Nat.beq v 32) && Nat.beq r q",
        "Sound/Value:Exp.twin_eq",
        "the low 32 and the low 8 bits differ",
    ),
    Defect(
        "select-keeps-nan",
        "Sym",
        "      | none => take .word b st fun b st => take .word c st fun c st =>\n",
        "      | none =>\n",
        "Sound/Value:tr_sound",
        "two relations have no common one",
    ),
    Defect(
        "map-ignores-key",
        "Sym",
        "  | .leaf j v, i => cond (Nat.beq j i) v none\n",
        "  | .leaf j v, i => cond (Nat.beq j i || Nat.beq j 0) v none\n",
        "Sound/Base:Map.get_of_put",
        "register 128 is not register 0",
    ),
    Defect(
        "lazy-keeps-value",
        "Sym",
        "(k (st.put d none))\n      (settle",
        "(k st)\n      (settle",
        "Sound/Run:micro_sound",
        "the flag has changed",
    ),
    Defect(
        "loose-is-equal",
        "Sym",
        "    | t => renew st r (some (t, v.val)) k",
        "    | _ => renew st r (some (.word, v.val)) k",
        "Sound/Run:loosenReg_sound",
        "the register is related to the value, not equal",
    ),
    Defect(
        "loose-forgets-one",
        "Sym",
        "  | r::rs, st, k => loosenReg r st fun st => loosenRegs rs st k",
        "  | r::rs, st, k => loosenReg r st fun st => loosenRegs rs { st with next := 0 } k",
        "Sound/Run:loosenRegs_sound",
        "the definition of the first register is taken for the second one",
    ),
    Defect(
        "definition-twice",
        "Sym",
        "  .any st.next f (k ({ st with next := st.next + 1 }.put",
        "  .any st.next f (k (st.put",
        "Sound/Run:renew_sound",
        "the next definition gets the same number",
    ),
    Defect(
        "low-of-double",
        "Sym",
        "cond (decide (v.tag = .s))\n",
        "cond (decide (v.tag = .s) || decide (v.tag = .d))\n",
        "Sound/Run:micro_sound",
        "the low half of a binary64 NaN is open",
    ),
    Defect(
        "move-of-any-width",
        "Sym",
        "cond (Nat.beq w 32 && C.float r)",
        "cond (Nat.ble w 32 && C.float r)",
        "Sound/Value:Cfg.moves_sound",
        "a move of 8 bits is no move of a float",
    ),
    Defect(
        "store-8-as-move",
        "Sym",
        "match cond (Nat.beq n 4) (C.moves v) none with",
        "match cond (Nat.ble 4 n) (C.moves v) none with",
        "Sound/Run:micro_sound",
        "the high half is stored as zero",
    ),
    Defect(
        "blur-keeps-bits",
        "Sym",
        "  | .d, .word | .d, .d => some .d\n",
        "  | .d, .word => some .word\n  | .d, .d => some .d\n",
        "Sound/Run:blurred_sound",
        "the NaN may change",
    ),
    Defect(
        "mask-does-not-divide",
        "Sym",
        "&& Nat.beq (C.unit % (m+1)) 0",
        "&& Nat.ble (C.unit % (m+1)) 8",
        "Sound/Run:aligned_sound",
        "a multiple of 8 need not be one of 16",
    ),
    Defect(
        "aligned-off-by-8",
        "Sym",
        "Nat.beq ((C.mod + o) % (m+1)) 0",
        "Nat.beq ((C.mod + o + 8) % (m+1)) 0",
        "Sound/Run:aligned_sound",
        "the address is 8 off",
    ),
    Defect(
        "or-of-set-bit",
        "Sym",
        "Nat.beq (Nat.land ((C.mod + o) % 16) n) 0",
        "Nat.ble (Nat.land ((C.mod + o) % 16) n) 15",
        "Sound/Run:clear_sound",
        "a bit that is set in both numbers is set in `or`, and a sum carries it",
    ),
    Defect(
        "or-forgets-the-start",
        "Sym",
        "Nat.beq (Nat.land ((C.mod + o) % 16) n) 0",
        "Nat.beq (Nat.land (o % 16) n) 0",
        "Sound/Run:clear_sound",
        "on x86-64 the first stack pointer is 8 more than a multiple of 16",
    ),
    Defect(
        "or-above-alignment",
        "Sym",
        "Nat.blt n 16 &&",
        "Nat.blt n 32 &&",
        "Sound/Run:clear_sound",
        "bit 4 of the stack pointer is not known",
    ),
    Defect(
        "low-half-of-double",
        "Sym",
        "cond (Nat.beq n 4 && v.part)",
        "cond (Nat.beq n 4 && (v.part || decide (v.tag = .d)))",
        "Sound/Value:shorten_sound",
        "the low half of a binary64 NaN is open",
    ),
    Defect(
        "two-bytes-of-float",
        "Sym",
        "cond (Nat.beq n 4 && v.part)",
        "cond (Nat.ble n 4 && v.part)",
        "Sound/Value:shorten_sound",
        "two bytes do not give the float back",
    ),
    Defect(
        "wide-load-is-word",
        "Sym",
        "let v := cond v.part v { v with tag := .half }",
        "let v := v",
        "Sound/Memory:scan_sound",
        "the high half comes from older bytes",
    ),
    Defect(
        "wide-load-unread",
        "Sym",
        "cond own (k v st) (.need (.can false a n) (k v st))",
        "k v st",
        "Sound/Memory:scan_sound",
        "the other four bytes may not be readable",
    ),
    Defect(
        "wide-load-of-2",
        "Sym",
        "Nat.beq n 8 && Nat.beq w.n 4",
        "Nat.beq n 8 && Nat.ble w.n 4",
        "Sound/Memory:scan_sound",
        "a write of 2 bytes does not give 4",
    ),
    Defect(
        "mixed-outside-frame",
        "Sym",
        "  cond own (.any st.next none (k",
        "  cond (own || !own) (.any st.next none (k",
        "Sound/Memory:scan_sound",
        "the bytes may not be readable",
    ),
    Defect(
        "apart-by-less",
        "Sym",
        "(cond (Nat.ble n d && ",
        "(cond (Nat.ble n (d+1) && ",
        "Sound/Memory:relate_cases",
        "the ranges share a byte",
    ),
    Defect(
        "frame-too-long",
        "Sym",
        "Nat.ble (2^64 - C.frame) o && Nat.ble (o+n) (2^64)",
        "Nat.ble (2^64 - C.frame) o && Nat.ble (o+n) (2^64+8)",
        "Sound/Memory:inFrame_sound",
        "the bytes reach into the frame of the caller",
    ),
    Defect(
        "text-with-a-size",
        "Sym",
        "    | some i => cond (Nat.beq i.size 0) (some i) none\n",
        "    | some i => some i\n",
        "Sound/Memory:insn_sound",
        "the machine reads the bytes of an instruction with a size",
    ),
    Defect(
        "text-past-its-end",
        "Sym",
        "cond (Nat.blt off (C.code.off + C.code.size) && Nat.blt off (2^64))",
        "cond (Nat.blt off (2^64))",
        "Sound/Memory:insn_sound",
        "there is no instruction",
    ),
    Defect(
        "fork-turned-round",
        "Sym",
        "(no st) (yes st)\n",
        "(yes st) (no st)\n",
        "Sound/Run:fork_sound",
        "zero means no",
    ),
    Defect(
        "callee-keeps-all",
        "Sym",
        "  | [] => Map.empty d\n  | r::rs => (keepOnly d old rs).put r (old.get r)",
        "  | [] => old\n  | r::rs => (keepOnly d old rs).put r (old.get r)",
        "Sound/Run:keepOnly_get",
        "the callee changes registers",
    ),
    Defect(
        "callee-stack-off",
        "Sym",
        "Nat.beq (o % C.unit) 0 && Nat.beq (2^64 % C.unit) 0",
        "Nat.beq (o % 8) 0 && Nat.beq (2^64 % C.unit) 0",
        "Sound/Run:back_sound",
        "the callee expects a multiple of 16",
    ),
    Defect(
        "kept-not-checked",
        "Function",
        "Nat.beq i r\n    | _ => false) &&\n  (e.mem",
        "Nat.beq i i || Nat.beq i r\n    | _ => false) &&\n  (e.mem",
        "Sound/Function:Checked.returned",
        "another register is given back",
    ),
    Defect(
        "writes-not-checked",
        "Function",
        "(e.mem.all fun w => C.inFrame w.addr w.n ||",
        "(e.mem.all fun w => C.inFrame w.addr 0 ||",
        "Sound/Function:Checked.returned",
        "a write past the frame",
    ),
    Defect(
        "failure-proves-all",
        "Sem",
        "  | .fail _, _, _ => False\n",
        "  | .fail _, _, _ => True\n",
        "Sem:Prog.wpH_mono",
        "nothing is known about the code there",
    ),
    Defect(
        "failure-behind-any",
        "Function",
        "| .any _ _ k | .peek",
        "=> k.all f\n  | .any _ _ _ => true\n  | .peek",
        "Sound/Function:Prog.all_wp",
        "the end behind it is not checked",
    ),
    Defect(
        "abort-comes-back",
        "Function",
        "    | none => Nat.beq C.ret 127) &&\n  c.back\n",
        "    | none => Nat.beq C.ret 127) &&\n  (c.back || !c.back)\n",
        "Sound/Function:Cfg.shape_checked",
        "a return of a function that never returns",
    ),
    Defect(
        "result-nan-free",
        "Sym",
        "(.need (.num64 v.val) (words rs (st.put r (some { v with tag := .word })) k))",
        "(words rs (st.put r (some { v with tag := .word })) k)",
        "Sound/Run:words_sound",
        "the bits of a NaN are open",
    ),
    Defect(
        "abi-of-any-mode",
        "Function",
        "C.link, C.mode, C.unit",
        "C.link, fun _ => true, C.unit",
        "Sound/Run:back_sound",
        "the caller has not set this mode",
    ),
    Defect(
        "heap-call-ends",
        "Sym+Sound/Run",
        "(.heap c.id args st.next c.res.length (cond c.back",
        "(.heap c.id args st.next c.res.length (cond false",
        "Sound/Run:back_sound",
        "the program goes on after a function that returns",
    ),
    Defect(
        "heap-load-unread",
        "Sem",
        "  | .peek i n a k, h, ρ => allowed h.rd (a.eval X.base ρ).toNat n = true ∧",
        "  | .peek i n a k, h, ρ => allowed h.rd (a.eval X.base ρ).toNat 0 = true ∧",
        "Sound/Memory:load_sound",
        "the bytes may not be readable",
    ),
    Defect(
        "heap-store-readable",
        "Sem",
        "  | .put n a v k, h, ρ => allowed h.wr (a.eval X.base ρ).toNat n = true ∧",
        "  | .put n a v k, h, ρ => allowed h.rd (a.eval X.base ρ).toNat n = true ∧",
        "Sound/Memory:store_sound",
        "an array that can only be read",
    ),
    Defect(
        "heap-load-short",
        "Sym",
        "(.peek st.next n v (k ⟨.word, 8*n, .node st.next⟩",
        "(.peek st.next n v (k ⟨.word, 8, .node st.next⟩",
        "Sound/Memory:load_sound",
        "n bytes have 8 n bits",
    ),
    Defect(
        "heap-load-twice",
        "Sym",
        "(.peek st.next n v (k ⟨.word, 8*n, .node st.next⟩ { st with next := st.next + 1 })))",
        "(.peek st.next n v (k ⟨.word, 8*n, .node st.next⟩ st)))",
        "Sound/Memory:load_sound",
        "the next definition gets the same number",
    ),
    Defect(
        "heap-store-half",
        "Sym",
        "(take (cond (Nat.ble n 4) .half .word) v st",
        "(take (cond (Nat.ble n 8) .half .word) v st",
        "Sound/Memory:store_sound",
        "the high half is open",
    ),
    Defect(
        "slot-of-4-bytes",
        "Sym",
        "        | some p => cond (Nat.beq n 8) (k ⟨.word, 64, .node p.1⟩ st) (.fail 0)",
        "        | some p => cond (Nat.ble n 8) (k ⟨.word, 64, .node p.1⟩ st) (.fail 0)",
        "Sound/Memory:load_sound",
        "half of a slot is not the address",
    ),
    Defect(
        "import-of-another",
        "Sym",
        "  C.imports.find? fun p => Nat.beq p.1 i\n",
        "  C.imports.find? fun p => Nat.ble p.1 i\n",
        "Sound/Run:run_sound",
        "the address of another function",
    ),
    Defect(
        "results-overwritten",
        "Sym+Sound/Run",
        "{ st' with next := st.next + c.res.length }",
        "{ st' with next := st.next }",
        "Sound/Run:back_sound",
        "the next definition gets the number of a result",
    ),
    Defect(
        "results-shifted",
        "Sym",
        "  | i, (r, t, b)::rs, st => arrived (i+1) rs (st.put r (some ⟨t, b, .node i⟩))",
        "  | i, (r, t, b)::rs, st => arrived i rs (st.put r (some ⟨t, b, .node i⟩))",
        "Sound/Run:arrived_sound",
        "two results are different",
    ),
    Defect(
        "imports-not-known",
        "Function",
        "C.shape c && C.imports.isEmpty",
        "C.shape c && (C.imports.isEmpty || !C.imports.isEmpty)",
        "Sound/Function:Cfg.fine_shape",
        "nothing says what the import does",
    ),
    Defect(
        "slot-from-2-bytes",
        "Segment",
        "cond (Nat.beq w.n n) w.sv",
        "cond (Nat.beq w.n n || Nat.beq w.n 2) w.sv",
        "Segment:slotAt_ok",
        "a write of 2 bytes does not fill a slot",
    ),
    Defect(
        "slot-of-word-short",
        "Segment",
        "  | .word => cond (Nat.ble bits 32) 4 8",
        "  | .word => cond (Nat.ble bits 33) 4 8",
        "Segment:Tag.size_word",
        "4 bytes do not give all of a word of 33 bits",
    ),
    Defect(
        "slot-of-number-short",
        "Segment",
        "  | .d => 8",
        "  | .d => 4",
        "Segment:Tag.of_size",
        "4 bytes do not give a binary64 number",
    ),
    Defect(
        "slot-of-half-long",
        "Segment",
        "fun p => ⟨C.slot p.1, p.2.tag.size p.2.bits, some p.2⟩,",
        "fun p => ⟨C.slot p.1, 8, some p.2⟩,",
        "Segment:fits_inv",
        "the 4 bytes after a slot with the tag half belong to another one",
    ),
    Defect(
        "slot-checked-short",
        "Segment",
        "fitsVar (fun o => slotAt C o (p.2.1.size p.2.2) e.mem) p",
        "fitsVar (fun o => slotAt C o 4 e.mem) p",
        "Segment:fits_inv",
        "a word needs 8 bytes",
    ),
    Defect(
        "fixed-slot-short",
        "Segment",
        "fitsVal fun o => slotAt C o 8 e.mem",
        "fitsVal fun o => slotAt C o 4 e.mem",
        "Segment:fits_inv",
        "a fixed value has 8 bytes",
    ),
    Defect(
        "fixed-value-new",
        "Segment",
        "decide (v = p.2) && p.2.old",
        "decide (v = p.2) && (p.2.old || !p.2.old)",
        "Segment:fixed_ok",
        "a definition of one round has another value in the next one",
    ),
    Defect(
        "head-bits-not-checked",
        "Segment",
        "v.tag.le p.2.1 && Nat.ble v.bits p.2.2",
        "v.tag.le p.2.1 && Nat.ble p.2.2 p.2.2",
        "Segment:places_ok",
        "the value can have more bits",
    ),
    Defect(
        "head-tag-not-checked",
        "Segment",
        "v.tag.le p.2.1 && Nat.ble v.bits p.2.2",
        "p.2.1.le p.2.1 && Nat.ble v.bits p.2.2",
        "Segment:places_ok",
        "half a value is not all of it",
    ),
    Defect(
        "slot-from-4-bytes",
        "Segment",
        "(cond (Nat.beq w.n 8) w.sv none)",
        "(cond (Nat.beq w.n 8 || Nat.beq w.n 4) w.sv none)",
        "Segment:slotAt_ok",
        "4 bytes were written, and the slot has 8",
    ),
    Defect(
        "slot-read-long",
        "Segment",
        "h.slots.map fun p =>\n    valOf (slotAt C p.1 (p.2.1.size p.2.2) e.mem)",
        "h.slots.map fun p =>\n    valOf (slotAt C p.1 (p.2.1.size 64) e.mem)",
        "Segment:fits_inv",
        "the invariant is about 8 bytes, and the slot of a short word has 4",
    ),
    Defect(
        "program-anywhere",
        "Contract",
        "  place : E.base.toNat % A.page = 0",
        "  place : E.base.toNat % 1 = 0",
        "Contract:Implements.placed",
        "an access that must be aligned faults if the program is not at a page",
    ),
    Defect(
        "program-too-high",
        "Sem+Contract",
        "E.base.toNat + E.size ≤ t",
        "E.base.toNat ≤ t",
        "Sound/Run:lands_sound",
        "the end of the program can be above the addresses of code",
    ),
    Defect(
        "return-between-instructions",
        "Sym",
        "  Nat.beq (off % C.step) 0 &&",
        "  Nat.beq (off % 1) 0 &&",
        "Sound/Run:lands_sound",
        "the processor faults at an address that is no multiple of 4",
    ),
    Defect(
        "page-of-one-byte",
        "Sym",
        "Nat.beq (C.page % C.step) 0",
        "Nat.beq (C.page % 1) 0",
        "Sound/Run:lands_sound",
        "the program can be at an odd address, and then no instruction is at a multiple of 4",
    ),
    Defect(
        "return-behind-program",
        "Sym",
        "  | some _ => Nat.blt off (C.code.off + C.code.size)",
        "  | some _ => Nat.ble off (C.code.off + C.code.size)",
        "Sound/Run:lands_sound",
        "the byte behind the program can be the first one that is no address of code",
    ),
    Defect(
        "return-not-checked",
        "Sym+Sound/Run",
        "C.inFrame low c.frame) && C.lands off)",
        "C.inFrame low c.frame) && (C.lands off || true))",
        "Sound/Run:back_sound",
        "the callee may expect a return address that the processor can go to",
    ),
    Defect(
        "fold-carry-without-carry-in",
        "Sym",
        "some ((i % 2^64 + j % 2^64 + n % 2^64) / 2^64)",
        "some ((i % 2^64 + j % 2^64 + n % 1) / 2^64)",
        "Sound/Value:foldTr_sound",
        "2^64 - 1 and 0 and a carry of 1 have a carry out",
    ),
    Defect(
        "fold-carry-of-any-size",
        "Sym",
        "some ((i % 2^64 + j % 2^64 + n % 2^64) / 2^64)",
        "some ((i + j + n) / 2^64)",
        "Sound/Value:foldTr_sound",
        "a number here can be 2^64 or more, and the register has its low 64 bits",
    ),
    Defect(
        "fold-carry-of-nan",
        "Sym",
        "  | .carry, ⟨.word, _, .const i⟩, ⟨.word, _, .const j⟩, ⟨.word, _, .const n⟩ =>",
        "  | .carry, ⟨_, _, .const i⟩, ⟨.word, _, .const j⟩, ⟨.word, _, .const n⟩ =>",
        "Sound/Value:foldTr_sound",
        "a float that is equal to a NaN up to its bits is not this number",
    ),
    Defect(
        "fold-borrow-as-carry",
        "Sym",
        "  | .carry, ⟨.word, _, .const i⟩, ⟨.word, _, .const j⟩, ⟨.word, _, .const n⟩ =>",
        "  | _, ⟨.word, _, .const i⟩, ⟨.word, _, .const j⟩, ⟨.word, _, .const n⟩ =>",
        "Sound/Value:foldTr_sound",
        "0 - 1 has a borrow, and 0 + 1 has no carry",
    ),
]

# No defect: the rule and the theorem stay as they are, and the proof cannot be finished.
MADE_UP = Defect(
    "made-up-limit",
    "Sound/Value",
    "theorem foldTr_sound {o : Tr}",
    "set_option maxRecDepth 20 in\ntheorem foldTr_sound {o : Tr}",
    "Sound/Value:foldTr_sound",
    "Lean gives up, although the theorem is true",
)


def needed():
    """The built modules that the core imports, without the core."""
    todo, seen = [f"AsIf/Machine/{f}" for f in CORE], set()
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        text = (ROOT / f"{f}.lean").read_text()
        todo += [
            m.replace(".", "/")
            for m in re.findall(r"^import (AsIf\.\S+)", text, re.MULTILINE)
        ]
    return sorted(seen - {f"AsIf/Machine/{f}" for f in CORE})


def run(defect):
    """The first file with an error, or None, and the error."""
    with tempfile.TemporaryDirectory() as name:
        work = Path(name).resolve()
        for f in needed():
            for x in (BUILT / f).parent.glob(Path(f).name + ".olean*"):
                to = work / "lib" / x.relative_to(BUILT)
                to.parent.mkdir(parents=True, exist_ok=True)
                to.symlink_to(x)
        env = dict(os.environ, LEAN_PATH=str(work / "lib"))
        for f in CORE:
            text = (ROOT / f"AsIf/Machine/{f}.lean").read_text()
            if defect and f in defect.file.split("+"):
                if text.count(defect.old) != 1:
                    return "?", f"{text.count(defect.old)} places in {f} instead of one"
                text = text.replace(defect.old, defect.new)
            source = work / f"src/AsIf/Machine/{f}.lean"
            olean = work / f"lib/AsIf/Machine/{f}.olean"
            for x in (source, olean):
                x.parent.mkdir(parents=True, exist_ok=True)
            source.write_text(text)
            r = subprocess.run(
                [
                    "lean",
                    f"--root={work / 'src'}",
                    "-DwarningAsError=true",
                    "-o",
                    olean,
                    source,
                ],
                capture_output=True,
                text=True,
                env=env,
                cwd=ROOT,
                check=False,
            )
            if r.returncode:
                out = (r.stdout + r.stderr).replace(f"{work / 'src'}/", "")
                errors = ERROR.findall(out)
                if not errors:
                    return "?", f"no error with a place in {f}: {out[:300]}"
                line = int(errors[0].split(":")[1])
                above = "\n".join(text.splitlines()[:line])
                names = re.findall(
                    r"^(?:theorem|def|structure|inductive) (\S+)", above, re.MULTILINE
                )
                return f"{f}:{names[-1]}", errors[0]
        return None, "accepted"


def judge(defect, where, message):
    """`found`, `mentions`, `limit`, or `unexpected` for an error in another place or none."""
    if where and GIVEN_UP.search(message):
        return "limit"
    if where != defect.found:
        return "unexpected"
    return "mentions" if MENTIONS.search(message) else "found"


def brief(message):
    return message.splitlines()[0][:150]


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("names", nargs="*")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.list:
        for d in DEFECTS:
            print(f"{d.name}: {d.file}, found in {d.found}. {d.why}")
        return 0
    known = {d.name for d in DEFECTS}
    if len(known) != len(DEFECTS) or not set(args.names) <= known:
        sys.exit(f"unknown or repeated names: {sorted(set(args.names) - known)}")
    chosen = [d for d in DEFECTS if not args.names or d.name in args.names]
    where, message = run(None)
    if where:
        sys.exit(f"the unchanged core fails: {where}: {brief(message)}")
    print("unchanged: accepted", flush=True)
    where, message = run(MADE_UP)
    word = judge(MADE_UP, where, message)
    print(f"{MADE_UP.name}: {word}: {where}: {brief(message)}", flush=True)
    if word != "limit" or where != MADE_UP.found:
        sys.exit(
            "the made-up case has to reach a limit of Lean in the proof named with it"
        )
    count = Counter()
    with ThreadPoolExecutor(args.jobs) as pool:
        for d, (where, message) in zip(chosen, pool.map(run, chosen)):
            word = judge(d, where, message)
            count[word] += 1
            note = f", not {d.found}" if word == "unexpected" else ""
            print(f"{d.name}: {word}{note}: {where}: {brief(message)}", flush=True)
    print(
        f"{len(chosen)} defects: {count['found']} found, {count['mentions']} where the proof only "
        f"names something that is gone, {count['limit']} at a limit of Lean, "
        f"{count['unexpected']} unexpected"
    )
    return 1 if count["limit"] or count["unexpected"] else 0


if __name__ == "__main__":
    sys.exit(main())
