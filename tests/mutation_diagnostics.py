"""Identify the failed check in a complete, serial GNU make transcript.

The target, the expected diagnostic and (where different) the failed
prerequisite are pinned together. Shared expressions identify the same
observable under several different single-site edits.
"""

import re
from typing import NamedTuple


class Check(NamedTuple):
    target: str
    pattern: re.Pattern[str]
    failed: str


CHECKS: dict[str, Check] = {}


def expect(target, names, pattern, *, failed=None):
    check = Check(
        target, re.compile(rf"^(?:{pattern})$", re.MULTILINE), failed or target
    )
    for name in names.split():
        if name in CHECKS:
            raise ValueError(f"duplicate diagnostic for {name}")
        CHECKS[name] = check


HEX_FLOAT = r"-?(?:0x[0-9a-f](?:\.[0-9a-f]+)?p[+-]\d+|inf|nan)"
HALF = r"[0-9a-f]{4}"


expect("claim-review", "claim-scope", r"CLM-118: no decoded image identified")
expect(
    "x86-text",
    "bf16-tie",
    r"(?:error: )?(?:\S*/)?build/Text_as_if_bf16\.lean:2:\d+: (?:error(?:\([^)]+\))?: )?(?:\(kernel\) application type mismatch|(?:Tactic )?`decide` proved)[^\n]*",
)
expect("cpu", "bf16-tie-run", r"CPU x=00008000 got=00000001 expected=0000")
expect(
    "packed",
    "row-nan-run",
    r"row\.S mxcsr=[0-9a-f]+ n=1 i=0 x=807fffff got=8000 want=8080",
)
expect(
    "row-text",
    "row-nan",
    r"(?:error: )?(?:\S*/)?build/Text_as_if_bf16_row\.lean:2:\d+: (?:error(?:\([^)]+\))?: )?(?:\(kernel\) application type mismatch|(?:Tactic )?`decide` proved)[^\n]*",
)
expect(
    "row-text",
    "masked-half",
    r"(?:error: )?(?:\S*/)?build/Text_as_if_bf16_masked\.lean:2:\d+: (?:error(?:\([^)]+\))?: )?(?:\(kernel\) application type mismatch|(?:Tactic )?`decide` proved)[^\n]*",
)
expect(
    "packed",
    "masked-half-run",
    r"row_masked\.S mxcsr=[0-9a-f]+ n=64 i=63 x=807fffff got=0001 want=8080",
)
expect("packed", "masked-blind", r"row_masked\.S compared 0 of 1 words")
expect(
    "bfone-recount",
    "bfone-products",
    r"BF16 FMA coverage mismatch: 4261217280 nonzero-product pairs, 278172264038400 weighted finite triples",
)
expect(
    "bfone-recount",
    "bfone-addends",
    r"BF16 FMA coverage mismatch: 4261217284 nonzero-product pairs, 278168003082236 weighted finite triples",
)
expect(
    "bfone-recount", "bfone-tags", r"BF16 FMA addend-only 55-message errors=16697055220"
)
expect(
    "frem",
    "frem-half-blind",
    r"Incomplete binary16 sweep: compared 1048560 of 4294967296 pairs",
)
expect("apple-controls", "gap-weight", r"ValueError: endpoint classification")
expect(
    "evidence-math",
    "metal-layout",
    r"ValueError: rule missed attainable minimum 3136 vs 1904",
)
expect(
    "evidence-math",
    "metal-tie",
    r"ValueError: rule missed attainable minimum 2240 vs 1904",
)
expect(
    "observation-oracles",
    "lost-fma",
    r"ValueError: odd: expected `3fc0 × 3f83 \+ 1780` \| `3fc5` \| `3fc5`",
)
expect(
    "observation-oracles",
    "clamped-weight",
    r"ValueError: wrong mixed prior at mass 11: \(56, 48, 58\)",
)
expect(
    "observation-oracles",
    "line-right-edge",
    r"ValueError: embedded interval at cell 6: got \[\] expected \[1\]",
)
expect(
    "observation-oracles",
    "line-target",
    r"ValueError: ambiguous target probe",
)
expect(
    "observation-oracles",
    "reflect-uniform",
    r"ValueError: one output, two signatures",
)
expect(
    "observation-oracles",
    "strip-too-wide",
    r"ValueError: wrong safe strip",
)
expect(
    "observation-oracles",
    "line-optimist",
    r"ValueError: adaptive n=3 m=2 d=1 p=0 b=0 left=1",
)
expect(
    "observation-oracles",
    "line-anchor",
    r"ValueError: residual n=4 m=2 d=1 mask=2 answer=2 p=0 left=2",
)
expect(
    "observation-oracles",
    "line-early",
    r"ValueError: collision with early advice",
)
expect(
    "evidence-vision",
    "line-continuation",
    r"ValueError: wrong continuation cost",
)
expect(
    "observation-oracles",
    "choice-pairs",
    r"ValueError: wrong split \(.*\) \(0, 0, 1\)",
)
expect(
    "observation-oracles",
    "choice-frozen",
    r"ValueError: missing interior answer \(.*\) \(0, 2\)",
)
expect(
    "observation-oracles",
    "choice-environments",
    r"ValueError: wrong admission \(.*\) \(0, 1, 2\)",
)
expect(
    "observation-oracles",
    "call-missing-input",
    r"ValueError: call contract coverage \(65, 88, 16, 243\)",
)
expect(
    "observation-oracles",
    "head-mixing",
    r"ValueError: two-tree budget incorrectly accepts the unrestricted ratio",
)
expect(
    "observation-oracles",
    "head-bounds",
    r"ValueError: overcharged decisive leader",
)
expect(
    "observation-oracles",
    "head-resume",
    r"ValueError: stale suffix or repeated weak probe",
)
expect(
    "observation-oracles",
    "head-rotation",
    r"ValueError: wrong excess at \(\(1, 1, 2\), 1, 0, 8\)",
)
expect(
    "observation-oracles",
    "head-dual",
    r"ValueError: wrong dual optimum at \(\(1, 1\), 1\)",
)
expect(
    "observation-oracles",
    "head-price-leak",
    r"ValueError: wrong price-blind tree minimum 0 vs 1",
)
expect(
    "observation-oracles",
    "head-forget-price",
    r"ValueError: wrong survey ratio 19/11 at \(\(1, 2, 2, 2\), True, True\)",
)
expect(
    "observation-oracles",
    "head-menu-rounding",
    r"ValueError: no subset of \[16, 2\] meets \(3, 15\) at \(3, 4, 5, 6\)",
)
expect(
    "observation-oracles",
    "head-dependent",
    r"ValueError: wrong conditional optimum for \(2, 1, Fraction\(1, 4\)\)",
)
expect(
    "oracle-thread-errors",
    "sweep-repeat",
    r"fault 3 gave prefix 64 instead of 8",
)
expect("softmax-sweep", "softmax-rank", r"softmax: unexpected shifted argument")
expect(
    "softmax-check",
    "softmax-upper",
    r"softmax pair a7000001 33000000 gap=33000001 direct=3effffff,3f000000 scaled=3effffff,3f000000",
)
expect(
    "softmax-check",
    "softmax-lower",
    r"softmax pair 3e7ffffe 3e800000 gap=33000000 direct=3f000000,3f000000 scaled=3f000000,3f000000",
)
expect(
    "softmax-check",
    "softmax-first",
    r"softmax row n=2 scaled=0 peak=00000000 k=1/0 winner=0/0 path=2/1 exp=0 sum=00000000 ref=40000000",
)
expect(
    "softmax-check",
    "softmax-reciprocal",
    r"softmax row n=3 scaled=0 peak=00000000 k=1/1 winner=1/0 path=4/4 exp=3 sum=40387ad4 ref=40387ad4",
)
expect(
    "softmax-check",
    "softmax-reverse",
    r"softmax row n=3 scaled=0 peak=00000000 k=2/2 winner=2/2 path=4/4 exp=3 sum=40400000 ref=403fffff",
)
expect(
    "softmax-check",
    "softmax-sixth",
    r"softmax shift=b4d00003 exp=3f7ffff9 direct=3efffffd,3f000002 scaled=3efffffd,3f000002",
)
expect("softmax-check", "softmax-readout", r"ValueError: unit probability")
expect("softmax-check", "softmax-readout-exp", r"ValueError: unit exponential")
expect("softmax-check", "softmax-readout-sum", r"ValueError: unit serial sum")
expect(
    "softmax-check",
    "softmax-calibration",
    r"ValueError: calibration reciprocal multiplication",
)
expect("observation-oracles", "softmax-gap", r"ValueError: wrong gap endpoint 3")
expect("observation-oracles", "softmax-endpoint", r"ValueError: wrong peak guard")
expect(
    "observation-oracles",
    "softmax-stock",
    r"ValueError: accepted a gate-only result as stock",
)
expect(
    "root-proof",
    "root-cut",
    r"(?:error: )?(?:\S*/)?build/CheckRoots\.lean:\d+:\d+: (?:error(?:\([^)]+\))?: )?(?:\(kernel\) application type mismatch|(?:Tactic )?`decide` proved)[^\n]*",
)
expect("divide-proof", "divide-cut", r"ValueError: div_f16_11_0_3_0")
expect(
    "bfone-proof",
    "bfone-far",
    r"(?:error: )?(?:\S*/)?build/CheckBFOnePositive\.lean:\d+:\d+: error: Type mismatch:?\n  ir_correct hn",
)
expect(
    "byte-lookup-llvm",
    "byte-table",
    r"ValueError: \('lookup_16_high', 'masks', 1\)",
)
expect(
    "ordered-llvm",
    "mean-no-radius mean-half-radius",
    r"ValueError: \('word', \d+, '([0-9a-f]{8})', '(?!\1')[0-9a-f]{8}'\)",
)
expect(
    "exact-reduce",
    "reduce-late reduce-early reduce-start reduce-format reduce-lanes reduce-wrap",
    rf"bad \w+ kind [0-7] n \d+ start {HEX_FLOAT}: {HEX_FLOAT} {HEX_FLOAT}",
)
expect(
    "lin-rec",
    "linrec-order linrec-wrap linrec-weight linrec-late linrec-resume linrec-narrow",
    r"bad \w+ n \d+ p \d+ d \d+",
)
expect("lin-rec", "linrec-poison", r"poison spreads to another state")
expect("lin-rec", "linrec-forget", r"a forgotten state is scanned: %[xs]")
expect(
    "row-nest",
    "rownest-swap rownest-overlap rownest-one-row rownest-square "
    "rownest-element rownest-lane rownest-rest rownest-falling "
    "rownest-carry rownest-place",
    r"\w+ differs: m \d+ n \d+ k -?\d+ overlap -?\d+ kind \d+ run \d+",
)
expect(
    "row-nest",
    "rownest-index rownest-last-tile rownest-guard",
    r"(?:\w+ differs: m \d+ n \d+ k -?\d+ overlap -?\d+ kind \d+ run \d+|\w+ pass: fault, m \d+ n \d+ k -?\d+ run \d+)",
)
expect("row-nest", "rownest-far-rows", r"rows 2\^63 bytes apart share a place")
expect(
    "row-nest",
    "rownest-pragma",
    r'accepted: \[.*!llvm\.loop !0\\n.*!\{!"llvm\.loop\.vectorize\.enable", i1 true\}.*\]',
)
expect("row-nest", "rownest-freeze", r"an address may be poison or undef")
expect("row-nest", "rownest-x32", r"RowNest p:32:32 loop analysis count=1")
expect(
    "exact-moments",
    "moments-columns moments-subnormal moments-hidden "
    "moments-sign moments-cross moments-digit moments-top "
    "moments-carry moments-scale moments-infinite "
    "moments-int-subclass moments-float-subclass moments-type "
    "moments-long moments-empty",
    r"(?:(?:mean|variance|pvariance|stdev|pstdev|_mean_stdev)\[[^\n]*\]: [^\n]+ != [^\n]+|not the exact sums of \[[^\n]*\])",
)
expect("exact-moments", "moments-patch", r"statistics\.patch and exact_sums\.h differ")
expect(
    "frem",
    "frem-limit frem-split frem-short frem-correct frem-infinite frem-first frem-early",
    rf"fmod\({HEX_FLOAT}, {HEX_FLOAT}\) = {HEX_FLOAT}, got {HEX_FLOAT} and {HEX_FLOAT}"
    rf"|fmod\({HALF}, {HALF}\) = {HALF}, got {HALF}",
)
expect(
    "frem",
    "frem-mask",
    r"fmod errno 24 bits: got 33/33 expected 33/0 at round \d+ i=\d+ n=\d+",
)
expect(
    "frem",
    "frem-alias",
    r"x86-64(?:-v[34])? (?:float|double) errno errno_(?:alias|read): changed",
    failed="frem-shapes",
)
expect(
    "frem",
    "frem-flush",
    r"changed a loop that flushes subnormals",
    failed="frem-shapes",
)
expect(
    "frem",
    "frem-freeze",
    r"half_loop: %[\w.]+ is used without freeze: \[.+\]",
    failed="frem-shapes",
)
expect(
    "frem",
    "frem-chain",
    r"x86-64(?:-v[34])? (?:float|double) (?:errno|pure) keep_chain: changed",
    failed="frem-shapes",
)
expect(
    "signed-portable",
    "sum-half-radius sum-zero",
    r"ValueError: \('wrong byte', \d+, '([0-9a-f]{16})', '(?!\1')[0-9a-f]{16}'\)",
)
expect(
    "nvfp4-vnni",
    "dot-tree",
    r"ValueError: \('wrong result or missing path', 'tree-0'\)",
)
expect(
    "oracle-scalar-regression",
    "hard-word",
    r"exp2\(\+x\)=3f804386 score=bcf3a937 exp2\(score\)=3f7ac6b1 denominator=3ffd6358 P\[1,0\]=O\[1,0\]=dV\[0,0\]=3efd5c74",
)
expect(
    "oracle-coverage",
    "vector-coefficient",
    r"ValueError: rerun the exhaustive AVX-512 sweep for \['kernels/x86_64/math_core_avx512\.h'\] with --sweep THREADS",
)
expect(
    "oracle-vector-regression",
    "atanh-packets",
    r"AVX-512 atanhf coefficient fault",
)
expect(
    "llvm-lowering",
    "bf16-freeze",
    r"ValueError: as-if(?:-cuts|-divide)? changed a BF16 load",
)
expect(
    "llvm-lowering",
    "bf16-one-lane",
    r"ValueError: as-if-odd changed the one-lane BF16 load in @(?:fma|addend)",
)
expect(
    "llvm-lowering",
    "zmm-width",
    r"ValueError: as-if-up-inverse omitted 512-bit requirement on @inverse",
)
expect(
    "up-inverse-ir",
    "inverse-rounding",
    r"ValueError: unexpected lowering\n(?:[^\n]*\n){0,6}[ \t]*%asif\.up = call .*@llvm\.x86\.avx512\.vfmadd\.ps\.512\(.*i32 8\)",
)
expect("oracle-second", "hard-sigmoid", r"sigmoidf bf1964d0 got=3eb584b2 want=3eb584b1")
expect(
    "oracle-second",
    "second-accepts",
    # First planted error, +0 in sigmoidf. Require the entire route and
    # boundary report, including the count of all polynomial evaluations.
    r"\('sweep', 1, 'sigmoidf', '0', '1'\): status 0\n"
    r"sigmoidf inputs=65536 wrong=0 unresolved=0 signaling=0 formula=0 nodes=18 "
    r"special=0 nan_block=0 polynomial=65536 extreme=0 wave=0 "
    r"boundaries=0 rejected=0 ties=0 tie_positive=0 tie_negative=0",
)
expect(
    "oracle-coverage",
    "neon-coefficient",
    r"ValueError: rerun the neon sweep for \['kernels/aarch64/math_core_neon\.h'\]",
)
expect(
    "oracle-coverage",
    "metal-coefficient",
    r"ValueError: rerun the metal sweep for \['kernels/metal/asif_math_core_cr\.metal'\]",
)
expect(
    "oracle-lean-source",
    "cbrt-lean-c",
    r"\+  let res : W := \(fsub \(fsub y3_hi X\) y3_lo\)\n(?:[^\n]*\n){0,3}The Lean model is not that of the C source\.",
)
expect(
    "oracle-lean-source",
    "core-lean-table",
    r"-def ASIF_HARD_EXP2 : List \(List W\) := \[\[0x33b8aa3b#32, 0x3f800000#32\][^\n]*\n\+def ASIF_HARD_EXP2 : List \(List W\) := \[\[0x33b8aa3b#32, 0x3f800001#32\][^\n]*\n(?:[^\n]*\n){0,3}The Lean model is not that of the C source\.",
)
expect(
    "proof",
    "exp2-lean-proof",
    r"(?:error: )?(?:\S*/)?AsIf/MathCore/Exp2Reject\.lean:7[4-7]:\d+: (?:error(?:\([^)]+\))?: )?(?:\(kernel\) application type mismatch|(?:Tactic )?`decide` proved)[^\n]*",
)
expect(
    "oracle-lean-core",
    "core-lean-round",
    r"rintf: [1-9]\d* differ, at (?:[0-9a-f]{8} ){3}Lean=[0-9a-f]{1,8} C=[0-9a-f]{1,8}",
)
expect(
    "oracle-lean-core",
    "core-lean-compare",
    r"flt: [1-9]\d* differ, at (?:[0-9a-f]{8} ){3}Lean=[0-9a-f]{1,8} C=[0-9a-f]{1,8}",
)
expect(
    "oracle-lean-source64",
    "cbrt64-lean-c",
    r"\+  let p : W64 := .*0x3fe9eb31f3076e9b#64.*\n(?:[^\n]*\n){0,3}Cbrt\.lean: the Lean model is not that of the C source\.",
)
expect(
    "oracle-lean-core64",
    "core64-lean-ties",
    r"drint: [1-9]\d* differ, at (?:[0-9a-f]{16} ){3}Lean=[0-9a-f]{1,16} C=[0-9a-f]{1,16}",
)
expect(
    "oracle-lean-core64",
    "core64-lean-cast",
    r"d2i32: [1-9]\d* differ, at (?:[0-9a-f]{16} ){3}Lean=[0-9a-f]{1,16} C=[0-9a-f]{1,16}",
)
expect(
    "oracle-lean-defined64",
    "defined64-lean-c",
    r"Cbrt\.lean: the conditions are not those of the C source\.",
)
expect(
    "oracle-lean-defined64",
    "defined64-lean-range",
    r"(?:error: )?(?:\S*/)?AsIf/Math64/DefinedC\.lean:7[1-3]:\d+: (?:error: )?unsolved goals\b(?:[^\n]*\n){1,6}[^\n]*whole a[^\n]*",
    failed="proof",
)
expect(
    "proof-sources",
    "other-code-x86 other-code-end",
    r"ValueError: AsIf/X86/Micro\.lean could run other code than it proves: \['implemented_by'\]",
)
expect(
    "proof-sources",
    "other-code-aarch64",
    r"ValueError: AsIf/AArch64/Micro\.lean could run other code than it proves: \['ImplementedBy'\]",
)
expect(
    "proof-sources",
    "other-code-lift",
    r"ValueError: AsIf/Machine/Lift\.lean could run other code than it proves: \['implemented_by'\]",
)
expect(
    "proof-sources",
    "other-code-loop",
    r"ValueError: AsIf/Machine/Loop\.lean could run other code than it proves: \['extern'\]",
)
expect(
    "proof-sources",
    "other-code-test",
    r"ValueError: tests/isa/X86Micro\.lean could run other code than it proves: \['implemented_by'\]",
)
expect(
    "proof",
    "other-code-macro",
    r"(?:tests/Audit\.lean:\d+:\d+: error: )?AsIf\.X86\.Machine32\.one' runs the code of AsIf\.X86\.Machine32\.two'",
)
expect(
    "llm-frontiers",
    "frontier-mxfp4-scale",
    r"MXFP4 scalar\[0\] got c633e0fa, expected c533e0fa",
)
expect(
    "llm-frontiers",
    "frontier-fp8-scale",
    r"E4M3 forward\[4096\] got 490d1106, expected 488d1106",
)
expect(
    "llm-frontiers",
    "frontier-topk-ties",
    r"Top-K scan ID\[0\] got 000000fa, expected 00000009",
)
expect(
    "llm-frontiers",
    "frontier-gradient-ties",
    r"gradient conversion failed at worker 4, entry 0",
)
expect(
    "llm-frontiers",
    "frontier-gradient-control",
    r"binary32 order changed 0 gradients, expected 619",
)
expect("llm-frontiers", "frontier-adam-decay", r"AdamW state fingerprint mismatch")
expect(
    "adamw-reference",
    "adamw-fingerprint",
    r"ValueError: AdamW fingerprint drift, expected \{'saved\.theta': 7168888708143226717, [^\n]+\}, found \[.+\('saved\.theta', 7168888708143226716\), .+\]",
)
expect("llm-paged-attn", "page-copy", r"a fork inside a page changed a cache")
expect(
    "llm-sampling",
    "sample-cap sample-tie sample-min-p",
    r"[ \t]+equal candidates, K = 0, 256, 257 and 512: FAIL",
)
expect(
    "llm-sampling",
    "sample-top-p",
    r"\[2/4\] 1-ULP Top-P nucleus flip: exact_sum=3f766667\(kept=3\) vs 1ulp_drift=3f666666\(kept=3\): FAIL",
)
expect("reduction-order", "order-query", r"ValueError: integer schedule")
expect(
    "reduction-windows",
    "reduction-short-fraction",
    r"ValueError: optimized wrong probe stream",
)
expect("norm-cells", "norm-upper-boundary", r"ValueError: wrong p=6, workers=1")
expect(
    "oracle-midpoints",
    "algebraic-odd-tie",
    r"ValueError: midpoints row [1-9]\d* expected b'hypot1f 44ffffff 45000001 lower=0 upper=-1 accept=0\\n', got b'hypot1f 44ffffff 45000001 lower=0 upper=-1 accept=1\\n'",
)
expect(
    "hypot",
    "hypot-margin",
    r"FAIL unflagged lane: x=[0-9a-f]{8} y=[0-9a-f]{8} z=[0-9a-f]{8} r=[0-9a-f]{8} got=(?:0 want=1|1 want=0)",
)
expect(
    "hypot",
    "hypot3-margin",
    r"FAIL 3D array: x=[0-9a-f]{8} y=[0-9a-f]{8} z=[0-9a-f]{8} r=[0-9a-f]{8} got=(?:0 want=1|1 want=0)",
)
expect(
    "hypot",
    "hypot3-tie",
    r"FAIL 3D tie: x=[0-9a-f]{8} y=[0-9a-f]{8} z=[0-9a-f]{8} r=[0-9a-f]{8} got=(?:0 want=1|1 want=0)",
)
expect(
    "head-test",
    "head-width",
    r"ValueError: component probe exited 1: accepted 0 or 4097 columns",
)
expect("nms-guards", "nms-order", r"NaN order mismatch n=\d+ i=\d+ end=[01]")
expect(
    "staged-root",
    "staged-bias",
    r"biased [0-9a-f]{8} returned [0-9a-f]{8} expected [0-9a-f]{8}",
)
expect(
    "lift-root",
    "lift-exponent",
    r"sqrt lane \d+ x=[0-9a-f]{8} got=[0-9a-f]{8} expected=[0-9a-f]{8}",
)
expect(
    "up-inverse-native",
    "late-zero",
    r"late n=4096 i=1 x=80000000 got=7f800000 expected=ff800000",
)
expect(
    "bf16-freeze",
    "freeze-dropped",
    r"-mattr=\+avx512bf16,\+avx512vl -O[02] copy changed:",
)
expect(
    "evidence-bf16",
    "evidence-bit",
    r"ValueError: main-hot-4096-odd-vs-zen_clean-s11: reference hash",
)


# GNU make exits 2 on a failed recipe. A signal or abnormal child exit
# can have the same outer status. Run one recipe at a time and require a
# complete footer naming the expected failing target, with ordinary exit 1.
FOOTER = re.compile(
    r"^make: \*\*\* \[(?:Makefile|[\w./-]+\.mk):\d+: ([\w.-]+)\] Error 1\n\Z",
    re.MULTILINE,
)
# These invalidate the entire run, even if embedded in a multiline witness.
BROKEN = re.compile(
    r"\b(?:SIG(?:SEGV|ILL|FPE|ABRT|BUS|KILL|TERM|INT|TRAP|PIPE|XCPU|HUP|QUIT|SYS)|"
    r"segmentation (?:fault|violation)|segfault|core dumped|killed|aborted|abort trap|"
    r"bus error|hangup|trace/breakpoint trap|broken pipe|bad system call|"
    r"floating point exception|illegal instruction|terminated|interrupted|"
    r"caught signal|died with|signal \d+|timed out|timeout|out of memory|"
    r"stack overflow|panic|LLVM ERROR|PLEASE submit a bug report|"
    r"internal compiler error|compiler crash|undefined (?:reference|symbol)|"
    r"AddressSanitizer|UndefinedBehaviorSanitizer|runtime error|"
    r"syntax error|unexpected token|unknown identifier|unknown constant|"
    r"command not found|no such file or directory|no space left on device|"
    r"permission denied|cannot (?:execute|run|find)|not installed|failed to execute)\b"
    r"|\b(?:exit status|exit code|status) (?:-[1-9]\d*|12[4-9]|1[3-9]\d|2\d\d)\b"
    r"|^(?:\S*/)?(?:[^\n:]+\.(?:[ch](?:pp)?|cc|S|ll|s|inc):\d+(?::\d+)?: "
    r"|clang(?:\+\+)?(?:-\d+)?: |ld(?:\.lld)?: |opt: )(?:fatal )?error:"
    r"|^\d+ errors? generated\."
    r"|^(?:\w+\.)*(?:SyntaxError|IndentationError|NameError|ImportError|"
    r"ModuleNotFoundError|KeyError|FileNotFoundError|TimeoutExpired|KeyboardInterrupt):?"
    r"|^make(?:\[\d+\])?: (?:\*\*\*|Nothing to be done|.+ is up to date)"
    r"|^Packed: skipped\b"
    r"|\x00|\ufffd",
    re.MULTILINE | re.IGNORECASE,
)
# CPython displays the source of Future.result while propagating a worker's
# exception. The parameter name on that one line is not a timeout verdict.
FUTURE_CALL = re.compile(
    r'^(  File "[^"\n]+/concurrent/futures/_base\.py", line \d+, in _result_or_cancel\n)'
    r"    return fut\.result\(timeout\)$",
    re.MULTILINE,
)
# Lean's #print axioms lines in tests/Audit.lean can name theorems ending in
# words like `failure` (e.g., AsIf.LinearProbe.Contract.failure). Strip only
# lines reporting standard axioms so real failures and bad axioms still match.
AXIOM_LINE = re.compile(
    r"^'AsIf(?:\.[A-Za-z0-9_']+)+' "
    r"(?:depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)"
    r"(?:, (?:propext|Classical\.choice|Quot\.sound))*\]"
    r"|does not depend on any axioms)$",
    re.MULTILINE,
)
# Apply this second filter only outside the expected diagnostic.
CONFLICT = re.compile(
    r"^(?:[\w.]*Error|[\w.]*Exception|SystemExit|[\w.-]+: (?:fatal )?error)(?::|$)"
    r"|^(?:[^\n]*?: )?(?:fatal )?error(?:\([^)\n]+\))?:"
    r"|^(?:FATAL:|FAIL\b|FAILED\b|bad \w+ (?:n|kind) |.+: FAIL$)"
    r"|(?<![-\w])(?:failed|failure|fatal)(?![-\w])",
    re.MULTILINE | re.IGNORECASE,
)
TRACEBACK = "Traceback (most recent call last):"
# Python propagates a failed Lean proof. No other
# subprocess failure is evidence for those checks.
PROPAGATED = re.compile(
    r"^subprocess\.CalledProcessError: Command '\[.*\]' returned non-zero exit status 1\.$",
    re.MULTILINE,
)
WRAPPERS = {
    "bf16-tie": "Text_as_if_bf16.lean",
    "row-nan": "Text_as_if_bf16_row.lean",
    "masked-half": "Text_as_if_bf16_masked.lean",
    "root-cut": "CheckRoots.lean",
    "bfone-far": "CheckBFOnePositive.lean",
}
# These drivers propagate a child failure with the driver's path. For the
# loop tests, also require the final nonzero count. A partial print before a
# crash does not establish that the comparisons ran to completion.
DRIVERS = {
    "exact-reduce": r"(?:fixed|random)",
    "lin-rec": r"driver",
    "row-nest": r"driver",
    "frem": r"(?:pairs|half)",
}
PATTERNS = tuple(dict.fromkeys(c.pattern for c in CHECKS.values()))


def conflict(body, name, check, found):
    """Check the rest of the log, including any additional error reports."""
    # Some multiline matches allow context between two specific lines.
    # Keep that context visible to all the conflict checks below.
    rest = check.pattern.sub(lambda m: "\n".join(m[0].splitlines()[1:-1]), body)
    if name in {"exp2-lean-proof", "defined64-lean-range"}:
        rest = re.sub(
            r"^error: (?:Lean exited with code 1|build failed)$",
            "",
            rest,
            flags=re.MULTILINE,
        )
    if check.target == "llm-sampling":
        summary = "FATAL: 1 sampling checks failed!"
        if rest.splitlines().count(summary) != 1:
            return "expected exactly one failing sampling probe"
        rest = rest.replace(summary, "")
    if found.startswith(
        ("bad ", "fmod(", "fmod errno ", "Incomplete binary16 sweep:")
    ) or re.match(r"^\w+ (?:differs:|pass: fault,)", found):
        marker = rf"^\S+/{DRIVERS[check.target]} failed$"
        rest, count = re.subn(marker, "", rest, flags=re.MULTILINE)
        if count != 1:
            return "missing or duplicate failed driver"
        if found.startswith("bad ") and not re.search(
            r"^checks [1-9]\d* bad [1-9]\d*$", rest, re.MULTILINE
        ):
            return "missing loop comparison count"
        if found.startswith(("fmod(", "fmod errno ")) and not re.search(
            r"^(?:11|24|53) bits: pairs [1-9]\d* slow or no quotient \d+ nan \d+ wrong [1-9]\d*$",
            rest,
            re.MULTILINE,
        ):
            return "missing remainder mismatch count"
    exceptions = int(found.startswith("ValueError: "))
    if name in WRAPPERS and (child := PROPAGATED.search(rest)):
        if WRAPPERS[name] not in child[0]:
            return child[0]
        rest = rest[: child.start()] + rest[child.end() :]
        exceptions += 1
    if rest.count(TRACEBACK) > exceptions:
        return "unexpected traceback"
    cleaned = AXIOM_LINE.sub("", rest)
    if line := CONFLICT.search(cleaned):
        return line[0] + cleaned[line.end() :].split("\n", 1)[0]
    for pattern in PATTERNS:
        if other := pattern.search(rest):
            return f"additional diagnostic {other[0]}"
    return None


def classify(target, name, status, output):
    """Return a verdict and its witness. A control has no defect name."""
    check = CHECKS.get(name)
    if name is not None and check is None:
        return "INCONCLUSIVE", f"unregistered defect {name}"
    if check and check.target != target:
        return "INCONCLUSIVE", f"{name} belongs to {check.target}"
    if status == 0:
        if check:
            return "SURVIVED", "make exited zero"
        if not output.strip():
            return "INCONCLUSIVE", "empty control log"
        if blocked := BROKEN.search(output) or CONFLICT.search(
            AXIOM_LINE.sub("", output)
        ):
            return "INCONCLUSIVE", blocked[0]
        if TRACEBACK in output or any(
            c.pattern.search(output) for c in CHECKS.values() if c.target == target
        ):
            return "INCONCLUSIVE", "diagnostic in passing control"
        return "PASS", "unmodified control"
    if not check:
        return "INCONCLUSIVE", f"unmodified control exited {status}"
    if name == "late-zero":
        # GNU make removes the intermediate objects after the recipe exits.
        output = output.removesuffix(
            "rm build/up-late.raw.o build/up-stock.raw.o build/up-mutant.raw.o\n"
        )
    footer = FOOTER.search(output)
    if status != 2 or not footer or footer[1] != check.failed:
        return "INCONCLUSIVE", f"exit {status}, expected make Error 1 at {check.failed}"
    body = output[: footer.start()]
    if TRACEBACK in body:
        body = FUTURE_CALL.sub(r"\1", body)
    if blocked := BROKEN.search(body):
        return "INCONCLUSIVE", blocked[0]
    if not (matched := check.pattern.search(body)):
        return "INCONCLUSIVE", "missing expected diagnostic"
    if check.failed not in {
        "root-proof",
        "exact-reduce",
        "lin-rec",
        "frem",
    } and check.pattern.search(body, matched.end()):
        return "INCONCLUSIVE", "duplicate diagnostic"
    if reason := conflict(body, name, check, matched[0]):
        return "INCONCLUSIVE", f"conflicting failure {reason}"
    return "caught", matched[0]


def self_test():
    """Synthetic classification controls. No executable or compiler is invoked."""
    cpu = "CPU x=00008000 got=00000001 expected=0000\n"
    row = "row.S mxcsr=1f80 n=1 i=0 x=807fffff got=8000 want=8080\n"
    end = "make: *** [kernels/targets.mk:13: cpu] Error 1\n"
    cases = 0

    def verify(want, text, *, name="bf16-tie-run", target="cpu", status=2):
        nonlocal cases
        cases += 1
        result = classify(target, name, status, text)
        if result[0] != want:
            raise ValueError(
                f"control {cases} expected {want}, got {result} for {text!r}"
            )

    verify("PASS", "./build/test-cpu\n", name=None, status=0)
    verify(
        "PASS",
        "'AsIf.LinearProbe.Contract.failure' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
        name=None,
        target="proof",
        status=0,
    )
    verify(
        "INCONCLUSIVE",
        "'AsIf.LinearProbe.Contract.failure' depends on axioms: [propext, sorryAx]\n",
        name=None,
        target="proof",
        status=0,
    )
    verify(
        "INCONCLUSIVE",
        "'AsIf.LinearProbe.Contract.failure' unexpected failure\n",
        name=None,
        target="proof",
        status=0,
    )
    verify("INCONCLUSIVE", cpu + end, name=None)
    verify("INCONCLUSIVE", cpu, name=None, status=0)
    verify("INCONCLUSIVE", "", name=None, status=0)
    verify(
        "INCONCLUSIVE",
        "Packed: skipped (requires AVX-512)\n",
        name=None,
        target="packed",
        status=0,
    )
    verify("caught", "./build/test-cpu\n" + cpu + end)
    verify("SURVIVED", cpu, status=0)
    verify("INCONCLUSIVE", cpu + end, name="unknown-defect")
    verify("INCONCLUSIVE", cpu * 2 + end)
    verify("INCONCLUSIVE", cpu + end, target="packed")
    for status in (1, -11, 124, 127, 139):
        verify("INCONCLUSIVE", cpu + end, status=status)
    for text in (
        cpu,
        end,
        row + end,
        "echo " + cpu + end,
        "    " + cpu + end,
        cpu.replace("expected=0000", "expected=0001") + end,
        cpu + end.replace("cpu", "packed"),
        cpu + end.replace("Error 1", "Error 139"),
        cpu + end.replace("Error 1", "Segmentation fault"),
        cpu + end + end,
        cpu + end.rstrip(),
    ):
        verify("INCONCLUSIVE", text)
    for conflict_text in (
        row.rstrip(),
        "src.c:5:4: error: missing expression",
        "src.cpp:3:2: error: static assertion failed",
        "clang++: error: linker command failed",
        "clang failed",
        "1 error generated.",
        "error: Foo.lean:3:8: unexpected token 'theorem'",
        "Foo.lean:3:8: error: unsolved goals",
        "ValueError: another check",
        "ModuleNotFoundError: No module named 'foo'",
        "SyntaxError: invalid syntax",
        "Segmentation fault (core dumped)",
        "Segmentation violation",
        "Trace/breakpoint trap",
        "Abort trap: 6",
        "Hangup",
        "compiler invocation failed",
        "ld.lld: undefined symbol: f",
        "unexpected failure",
        "clang: command failed with exit code 1",
        "Tool not installed",
        "Cannot run opt",
        "Command 'x' returned non-zero exit status 139.",
        "fatal: not a git repository",
        "subprocess.CalledProcessError: Command 'x' died with <Signals.SIGSEGV: 11>.",
        "make: bash: No such file or directory",
        "timeout: killed",
        "bash: line 2: tool: command not found",
        "AddressSanitizer: heap-buffer-overflow",
        TRACEBACK,
    ):
        verify("INCONCLUSIVE", conflict_text + "\n" + cpu + end)
        verify("INCONCLUSIVE", cpu + conflict_text + "\n" + end)
    hit = "ValueError: main-hot-4096-odd-vs-zen_clean-s11: reference hash"
    args = {"name": "evidence-bit", "target": "evidence-bf16"}
    tail = end.replace("cpu", args["target"])
    verify("caught", f"{TRACEBACK}\n{hit}\n" + tail, **args)
    frame = (
        '  File "/lib/python3.14/concurrent/futures/_base.py", line 312, in _result_or_cancel\n'
        "    return fut.result(timeout)\n"
    )
    worker = f"{TRACEBACK}\n{frame}{hit}\n"
    verify("caught", worker + tail, **args)
    verify("INCONCLUSIVE", worker + "TimeoutError\n" + tail, **args)
    verify("INCONCLUSIVE", worker + "timeout\n" + tail, **args)
    verify("INCONCLUSIVE", worker.replace("_base.py", "test.py") + tail, **args)
    verify("INCONCLUSIVE", f"{TRACEBACK}\n    raise {hit}\n" + tail, **args)
    verify("INCONCLUSIVE", f"{TRACEBACK}\nKeyError: 'manifest.json'\n" + tail, **args)
    args = {"name": "bfone-far", "target": "bfone-proof"}
    tail = end.replace("cpu", args["target"])
    proof = "build/CheckBFOnePositive.lean:9:2: error: Type mismatch\n  ir_correct hn\n"
    verify("caught", proof + tail, **args)
    verify("INCONCLUSIVE", proof.replace("ir_correct", "other") + tail, **args)
    verify(
        "INCONCLUSIVE",
        "ValueError: (', 134217728', '...125829120...')\n" + tail,
        **args,
    )
    verify("INCONCLUSIVE", proof + "error: build failed\n" + tail, **args)
    args = {"name": "frem-flush", "target": "frem"}
    hit = "changed a loop that flushes subnormals\n"
    verify("caught", hit + end.replace("cpu", "frem-shapes"), **args)
    verify("INCONCLUSIVE", hit + end.replace("cpu", "frem"), **args)
    args = {"name": "cbrt-lean-c", "target": "oracle-lean-source"}
    hit = "+  let res : W := (fsub (fsub y3_hi X) y3_lo)\n"
    tail = "The Lean model is not that of the C source.\n" + end.replace(
        "cpu", args["target"]
    )
    verify("caught", hit + "   y\n" + tail, **args)
    verify("INCONCLUSIVE", hit + "error: unrelated\n" + tail, **args)
    args = {"name": "linrec-late", "target": "lin-rec"}
    hit = "/tmp/case/driver failed\nbad loop n 12 p 1 d 2\n"
    tail = end.replace("cpu", args["target"])
    verify("caught", hit + "checks 11 bad 1\n" + tail, **args)
    verify("INCONCLUSIVE", hit + tail, **args)
    verify("INCONCLUSIVE", hit + "checks 11 bad 0\n" + tail, **args)
    args = {"name": "mean-no-radius", "target": "ordered-llvm"}
    hit = "ValueError: ('word', 1, '00000000', '00000001')\n"
    tail = end.replace("cpu", args["target"])
    verify("caught", hit + tail, **args)
    verify("INCONCLUSIVE", hit.replace("00000001", "00000000") + tail, **args)
    args = {"name": "frem-limit", "target": "frem"}
    hit = (
        "/tmp/case/pairs failed\nfmod(0x1p+0, 0x1p-2) = 0x0p+0, got 0x1p-1 and 0x0p+0\n"
    )
    tail = "24 bits: pairs 23 slow or no quotient 1 nan 1 wrong 1\n" + end.replace(
        "cpu", args["target"]
    )
    verify("caught", hit + tail, **args)
    verify("INCONCLUSIVE", hit + tail.replace("wrong 1", "wrong 0"), **args)
    args = {"name": "second-accepts", "target": "oracle-second"}
    hit = (
        "('sweep', 1, 'sigmoidf', '0', '1'): status 0\n"
        "sigmoidf inputs=65536 wrong=0 unresolved=0 signaling=0 formula=0 nodes=18 "
        "special=0 nan_block=0 polynomial=65536 extreme=0 wave=0 boundaries=0 "
        "rejected=0 ties=0 tie_positive=0 tie_negative=0\n"
    )
    tail = end.replace("cpu", args["target"])
    verify("caught", hit + tail, **args)
    for wrong in (
        hit.replace("'0', '1'", "'0', '0'"),
        hit.replace("polynomial=65536", "polynomial=65535"),
        hit.split(" special=")[0] + "\n",
        hit.replace("rejected=0", "rejected=1"),
    ):
        verify("INCONCLUSIVE", wrong + tail, **args)
    print(f"Passed {cases} synthetic diagnostic controls.")
