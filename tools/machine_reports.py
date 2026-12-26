"""Expected results for the machine and backend checks in hosted CI.

Keep these inventories independent of the test drivers. In particular, a
driver which drops its last case can exit successfully with a shorter list.
"""

import re


def _hlo(width, functions, size, theorems, files, edits):
    """Each edit must reach the text reader and the generated-source check."""
    name = f"math{width}.mlir"
    for what, line, module in edits:
        prefix = f"{name}: planted a change of {what}: "
        yield prefix + f"{name} differs from the build in line {line} after the comment"
        yield prefix + (
            f"AsIf/TPU/HLO/Text{width}/{module}.lean differs from what `write` makes"
        )
    yield (
        f"{name}: {functions} functions and the head, {size} bytes, are in the build with "
        f"{theorems} theorems, and {files} files are as written"
    )


def _public(stems):
    return " ".join(f"as_if_{s}_cr" for s in stems.split())


# Both architectures have the first three helper proofs and two public ones.
HELPERS = ("asif_m64_normalize", "asif_m64_cbrt_search", "asif_m64_cbrt_guess")
SHORT = tuple(f"{arch} {fn}" for arch in ("x86", "arm64") for fn in HELPERS)

# The micro inventories are ordered. Each compact row names the change and
# gives its observed counts on the pinned vectors, independently of the drivers.
MICRO = {"x86-micro", "arm-micro"}


def _cases(table):
    for entry in table.split("|"):
        counts, name = entry.split(maxsplit=1)
        yield name.strip(), list(map(int, counts.split("/")))


def _x86():
    # Records affected / first witness, then model-only and CPU-only stops
    # for the five changes which never produce another result.
    table = """
4700/1 add sub | 2363/1 sub add | 655/1 mul add | 14/3 mulhu mulhs |
233/1 mulhs mulhu | 5254/1 and or | 2599/1 or xor | 5304/2 xor or | 2738/1 shl shr |
4588/1 shr sar | 359/2 sar shr | 1159/5 ult slt | 4759/11 eq ult | 116/1 dadd dsub |
117/1 dsub dadd | 328/1 dmul ddiv | 98/1 ddiv dmul | 181/7 dlt dle | 119/17 dle dlt |
32/3 deq dle | 120/7 duno deq | 48/1 sadd ssub | 40/1 ssub sadd | 37/1 smul sdiv |
35/1 sdiv smul | 192/6 slts sles | 125/6 sles slts | 31/1 seqs sles |
133/4 suno seqs | 3299/3 zext sext 32 | 274/2 sext zext 32 | 641/4 zext sext 8 |
15/1 sext zext 8 | 12/2 zext sext 16 | 12/3 sext zext 16 | 49/1 clz ctz 64 |
48/1 ctz clz 32 | 276/4 dneg dabs | 268/1 sneg sabs | 15/1 dsqrt drint |
15/2 ssqrt srint | 437/8 drint dfloor | 81/2 dfloor dtrunc | 57/1 dceil drint |
57/1 dtrunc dfloor | 481/2 srint sfloor | 105/2 sfloor strunc | 57/3 sceil srint |
81/1 strunc sfloor | 77/7 i2d u2d 32 | 154/3 i2d u2d 64 | 140/1 i2s u2s 32 |
69/7 i2s u2s 64 | 265/9 d2iX d2iA 32 | 131/11 d2iX d2iA 64 | 231/3 s2iX s2iA 32 |
130/3 s2iX s2iA 64 | 150/1 quot rem | 150/1 rem quot | 278/4 carry borrow |
395/6 borrow carry | 4858/1 keep the upper lanes | 4732/5 keep CF | 4374/1 keep ZF |
4174/1 keep SF | 4395/9 keep OF | 4174/4 keep PF | 1502/1 low writes all |
276/8/0/65 no guard | 13277/1 size + 1 | 7/6 jp rel8 never jumps |
8/1/8/0 a displacement of 4 bytes has no sign |
148/26 the carry out of ADC ignores CF | 395/2 the borrow of SBB ignores CF |
43/15 OF of INC is 0 | 24/9 OF of INC is 0, 64 bits | 41/3 OF of DEC is 0 |
24/10 OF of DEC is 0, 64 bits |
356/6 OF of SHLD and SHRD is undefined for a count of 1 | 116/26 dadd: x + -x is -0 |
48/26 sadd: x + -x is -0 | 117/1 dsub: x - x is -0 | 40/1 ssub: x - x is -0 |
385/1 dfma: an exact zero is -0 | 376/8 sfma: an exact zero is -0 |
154/83 i2d 64: a tie goes up | 69/59 i2s 64: a tie goes up |
949/1 no VEX: the lanes 2 and 3 become 0 | 54/1 ADDPD: the operands swapped |
54/2 SUBPD: the operands swapped | 54/1 DIVPD: the operands swapped |
66/3 ADDPD is SUBPD | 66/3 SUBPD is ADDPD | 66/1 DIVPD is MULPD | 66/2 XORPD is ORPD |
66/3 ADDPD, lane 1: the source from lane 0 |
66/1 SUBPD, lane 1: the source from lane 0 |
66/1 DIVPD, lane 1: the source from lane 0 |
66/1 XORPD, lane 1: the source from lane 0 | 66/3 ADDPD is ADDSD |
66/1 SUBPD is SUBSD | 66/1 DIVPD is DIVSD | 66/1 MOVAPD: the lanes swapped |
66/1 MOVAPD is MOVSD | 66/2 UNPCKLPD: the operands swapped |
66/1 UNPCKLPD: the source from lane 1 | 66/1 UNPCKLPD is UNPCKHPD |
210/1/118/0 MOVUPD: a load faults if the address is not aligned |
63/1 MOVUPD: a load has the lanes swapped |
78/3/36/0 a store of 16 bytes faults if the address is not aligned |
78/1 a store of 16 bytes has the lanes swapped | 62/1 CVTSI2SD clears lane 1 |
62/6 CVTSI2SD reads 32 bits | 62/3 CVTSI2SD is unsigned |
241/14 MULPD: the operands swapped | 281/2 MULPD is ADDPD | 281/1 MULPD is DIVPD |
281/1 MULPD: a product in binary32 | 281/2 MULPD, lane 1: the source from lane 0 |
281/1 MULPD is MULSD | 281/1 MULPD: lane 1 is 0 | 147/1 MOVSD: a load keeps lane 1 |
147/1 MOVSD: a load clears the lanes 2 and 3 | 147/1 MOVSD loads 4 bytes |
147/1 MOVSD loads 16 bytes | 147/1 MOVSD is MOVDDUP | 147/1 MOVSD loads into lane 1 |
147/1/71/0 MOVSD: a load faults if the address is not aligned |
194/1 POPCNT keeps CF | 194/2 POPCNT keeps ZF | 194/1 POPCNT keeps SF |
194/1 POPCNT keeps OF | 194/5 POPCNT keeps PF |
194/1 POPCNT: ZF is 1 if the source is not 0 |
25/1 POPCNT: ZF of 32 bits from the whole register |
25/1 POPCNT of 32 bits counts 64 | 25/3 POPCNT of 64 bits counts 32
"""
    for name, (count, first, *stops) in _cases(table):
        prefix = f"defect {name}: {count} records have it, number {first}"
        if stops:
            model, cpu = stops
            yield (
                f"{prefix} is the first. No result differs: {model} where only the model "
                f"stops, {cpu} where only the CPU does"
            )
        else:
            yield f"{prefix} has another result"


def _arm():
    # Different results / stops / refusals, with trailing zeroes omitted.
    table = """
0 none | 1 vector-result | 1 vector-word | 0 vector-deleted | 10974 all-other |
0/10974 all-stop | 0/0/11144 all-refused | 99 adc-carry | 208 add-overflow |
21 adr-sign | 42 adrp-page | 27 bfm-mask | 8 bif-operands | 55 bl-link | 2 blr-order |
150 branch-sign | 177 ccmp-else | 6 clz-width | 53 condition-hi | 45 condition-gt |
88 condition-nv | 30 csneg | 6/36 extend-sign | 27 extr-order | 37 fabd-abs |
74 fcmp-unordered | 32 fcsel-high | 117 fcvtms | 28 fixed-point | 82 fmadd-sign |
23 fmov-imm | 16 fnmul | 2083 high-lane | 79/1 ldp-second | 2 ldrsw |
109/1 load-size | 64 logical-imm | 7 movi | 18 movk | 13 msub | 28 post-index |
265/6 register-31 | 18 ror | 27 sbfm-sign | 24 shift-amount | 0/97 sp-alignment |
13 stack-target | 518 sub-carry | 253 sub-overflow | 10 ubfm-insert | 7 umull |
38 udiv-zero | 7 smulh | 11 unsigned | 938 word-result | 118 fadd-pair |
121 fsub-pair | 134 fdiv-pair | 139 pair-low | 135 pair-high | 326 pair-lane |
366 pair-scalar | 59 dup-index | 60 dup-scalar | 50 dup-insert |
15 adcs-word-carry-in | 7 csinc-wrap | 10 ccmp-word-equal | 28 ccmp-word-overflow |
15 ccmn-overflow | 5 cmp-equal | 3 cmp-overflow | 6 cmn-overflow | 4 adds-word-carry |
14 fccmp-zeros | 15 fccmp-unordered | 66 fmla-separate | 37 fmla-separate-low |
34 fmla-separate-high | 176 fmla-lane | 201 fmla-lane-n | 248 fmla-addend-lane |
180 fmla-addend | 7 fmla-order | 249 fmla-sign | 345 fmla-width | 306 fmla-scalar |
227 fmla-upper-kept | 293 fmla-mul | 1549 element-index | 780 element-low |
769 element-high | 844 element-register | 25 fmul-element-late |
894 fmul-element-each | 21 fmul-element-order | 945 fmul-element-add |
845 fmul-element-div | 1158 fmul-element-width | 1011 fmul-element-scalar |
1168 fmul-element-kept | 907 fmul-element-lane-n | 81 fmla-element-separate |
11 fmla-element-late | 355 fmla-element-each | 8 fmla-element-order |
459 fmla-element-sign | 699 fmla-element-width | 631 fmla-element-scalar |
465 fmla-element-kept | 499 fmla-element-addend | 179 ld1r-base | 179 ld1r-base-16 |
168/11 ld1r-before | 162/4 ld1r-width | 178 ld1r-upper-zero | 179 ld1r-upper-kept |
168/11 ld1r-pair | 0/15 ld1r-sp
"""
    for name, counts in _cases(table):
        results, stops, refused = counts + [0] * (3 - len(counts))
        yield f"ok {name}: {results} another result, {stops} stops, {refused} refused"


BY_TARGET: dict[str, tuple[str, ...]] = {
    "x86-micro": (
        "python3 -BO tests/isa/x86_micro.py",
        "13277 records, 0 mismatches, 1008 faults, 3221 undefined flags",
        "257 more records in other modes, which the theorems exclude",
        "39 mismatches if the NaN of a fused operation ignores the negation",
        "12269 records without a fault tell a wrong result, a stop and a refusal apart",
        "MXCSR 3f80: 16 of 65 records differ from the model",
        "MXCSR 5f80: 20 of 64 records differ from the model",
        "MXCSR 7f80: 23 of 65 records differ from the model",
        "MXCSR 9fc0: 3 of 63 records differ from the model",
        *_x86(),
        "137 planted defects, 0 missed",
        "found by another result: 132, only by a stop of the model: 4, only because it goes on where the CPU had a fault: 1",
        "a wrong output bit is found",
        "a wrong next address is found",
        "a wrong code byte is found",
        "a wrong seed is found",
        "811 rows of the opcode tables, 0 without a record",
    ),
    "arm-micro": (
        "lake env lean -DwarningAsError=true --run tests/isa/ArmMicro.lean check tests/isa/apple-micro.vectors",
        "11144 vectors, 8851 different words, 170 faults",
        "0 different: 0 another result, 0 stops, 0 refused",
        "python3 -B tests/isa/arm_micro.py plant tests/isa/apple-micro.vectors",
        "ok archive: SHA-256 60d5018b",
        "ok archive without its last vector: refused",
        "ok archive with a vector twice: refused",
        *_arm(),
        "115 planted defects, 0 missed",
        "found by another result: 112, a stop: 2, a refusal: 0",
    ),
    "machine-stops": (
        "Stop diagnostics agree on 10 functions",
        "without a branch with two targets: found by behind, choice, ptx",
        "without an unknown register in a jump: found by settle",
        "without `Cfg.loose`: found by loose",
        "without an imported function: found by import",
        "without an unknown register at the end: found by observed",
    ),
    "machine-ptx": (
        "PTX controls checked stale text, dead statement, Lean limit, no end, no statement",
        "PTX asif_m64_normalize: same passes, changed found, other passes",
        "PTX asif_m64_copy: same passes, changed found, other passes",
        "PTX asif_m64_trig_above: same passes, changed found, other passes",
        (
            "9 cases end as they must: 3 found, 6 pass; 0 do not; 0 are unknown, "
            "0 of them at a limit; 0 are refused. Another change took the "
            "place of 0 more at a limit and of 0 more that are refused"
        ),
    ),
    "ptx64-lean": (
        "158 functions and 10 tables are the text of the PTX modules",
        "the check sees 14 of 14 planted defects",
        "binary64: 158 functions, 7538 instructions and 524 calls have none of the faults that ptx_rules.py lists",
        "binary64: a mov instead of one of the 86 cvta is seen each time",
        "binary32: 120 functions, 67468 instructions and 77 calls have none of the faults that ptx_rules.py lists",
        "binary32: a mov instead of one of the 96 cvta is seen each time",
        "except asif_m64_ln_term: 1 ld.param through a register",
        "except as_if_erfcxf: a path does not write %r1392 %r1393",
        "except as_if_j1f: a path does not write %r939",
        "the rules refuse 148 of 148 wrong texts",
        "each of the 60 reports in ptx_rules.py is needed for one of them",
        "docs/ptx.md has the 8 sentences with these numbers",
        # ptx_forms generates the Lean inputs. ptx_forms_record regenerates
        # them independently before comparing their hashes and the answers.
        "384 tests, 136 instructions, 349551 rows",
        "388 functions, 384 tests, 349551 rows, 4257408 bytes",
        "384 tests, 136 instructions, 349551 rows",
        "384 tests, 349551 rows: no wrong word on Tesla T4 (sm_75)",
        "the words are those of the Lean semantics now",
        "9 of 9 corrupted records are rejected",
        "38 public functions have their final theorem: "
        + _public(
            "acos acosh acospi asin asinh asinpi atan atan2 atan2f atanh atanpi cbrt cos cosh "
            "cospi exp exp10 exp2 expm1 fma fmaf fmod fmodf hypot hypotf log log10 log1p log2 "
            "pow powf rsqrt sin sinh sinpi tan tanh tanpi"
        ),
        "13 of them have the hypothesis Places: "
        + _public(
            "acos acospi asin asinpi atan atan2 atan2f atanpi cosh sinh tan tanh tanpi"
        ),
        "0 are open: none",
        "the check sees 10 of 10 planted defects",
        "the reader refuses 10 of 10 wrong texts",
    ),
    "tpu-text-proof": (
        *_hlo(
            64,
            203,
            376563,
            44,
            67,
            (
                ("an operation", 2967, "Sin"),
                ("a constant", 3063, "Tan"),
                ("a table", 1849, "ExpCore"),
            ),
        ),
        *_hlo(
            32,
            313,
            1833439,
            100,
            18,
            (
                ("an operation", 16163, "Parts11"),
                ("a constant", 17504, "Parts13"),
                ("a table", 16897, "Parts13"),
            ),
        ),
    ),
    "machine-bytes-ci": (
        *SHORT,
        (
            "34 cases end as they must: 10 found, 0 equal, 18 pass, 6 without a rule for the instruction; "
            "0 do not; 0 are refused; 0 are unknown, 0 of them at a limit. "
            "Replacements after a limit: 1, after refusal: 1. Not tried: 0 slots"
        ),
    ),
    "machine-bytes": (
        *SHORT,
        "x86 as_if_exp_cr",
        "x86 as_if_sinpi_cr",
        "x86 asif_m64_limbs",
        "x86 as_if_log2_cr",
        "x86 as_if_powf_cr",
        "arm64 as_if_exp_cr",
        "arm64 as_if_sinpi_cr",
        "arm64 asif_m64_free",
        "arm64 as_if_log_cr",
        (
            "86 cases end as they must: 26 found, 0 equal, 45 pass, 15 without a rule for the instruction; "
            "0 do not; 0 are refused; 0 are unknown, 0 of them at a limit. "
            "Replacements after a limit: 20, after refusal: 5. Not tried: 0 slots"
        ),
    ),
    "machine-bytes32": (
        "x86 as_if_eluf_cr 0x1205b 7801 same: proved",
        "x86 as_if_eluf_cr 0x1205b 7901 reverse: rejected",
        "x86 as_if_eluf_cr 0x1205b 0601 unsupported: no rule",
        "arm64 as_if_eluf_cr 0x13adc 4800f837 same: proved",
        "arm64 as_if_eluf_cr 0x13adc 4800f836 reverse: rejected",
        "arm64 as_if_eluf_cr 0x13adc 4800f800 unsupported: no rule",
    ),
    "quant-defects": (
        (
            "20 changes found, 6 controls pass, 2 without a rule for the instruction, "
            "0 do not end as they must, 0 are refused, 4 are unknown, 4 of them at a limit, 4 of these are known"
        ),
    ),
    "machine-defects": (
        (
            "84 defects: 77 found, 7 where the proof only names something that is gone, "
            "0 at a limit of Lean, 0 unexpected"
        ),
    ),
}


def unexpected(target: str, line: str) -> bool:
    """Reject contradictory reports after the exact receipts have been consumed.

    Scope this to the current recipe. An intermediate attempt can honestly
    report a limit or refusal. PTX even tests its own diagnostic for WRONG.
    """
    if target not in BY_TARGET:
        return False
    if target in MICRO:
        # The Arm checker echoes archive comments. Make can leave a directory
        # after the last target. Neither is an additional result.
        return bool(line) and not line.startswith(("#", "make:", "make["))
    if re.match(r"^\d+ (?:cases end |changes found|defects:)", line):
        return True
    if target == "ptx64-lean":
        return line.startswith(
            (
                "binary64:",
                "binary32:",
                "except ",
                "the check sees ",
                "the rules refuse ",
                "each of the ",
                "docs/ptx.md ",
                "the words are ",
                "expected.bin ",
                "the reader refuses ",
            )
        ) or bool(
            re.match(r"^\d+ (?:functions|tests|public functions|of |are open)", line)
        )
    if target == "tpu-text-proof":
        return bool(re.match(r"^math\d+\.mlir: (?:\d+ |planted a change of )", line))
    if target == "machine-stops":
        return line.startswith(("Stop diagnostics ", "without ", "BAD "))
    if target == "machine-defects":
        return bool(re.match(r"^[\w-]+: unexpected\b", line))
    if target == "quant-defects":
        return bool(re.match(r"^\w+ \w+: (?:WRONG|UNKNOWN|refused):", line))
    if line.startswith(("WRONG:", "UNKNOWN:", "PTX ", "x86 ", "arm64 ", "planned: ")):
        return True
    return bool(re.match(r"^(?:\w+|no rule): (?:WRONG|UNKNOWN):", line))
