"""Expected complete lines for individual make targets.

A repeated panel belongs to every target that runs it. Outputs are pinned
independently of their producers. Keep edits here separate from the logic
that reads the trace and rejects missing or contradictory lines.
"""

ORDERED_SQ = (
    "cases=7864 accept=2893 reject=1717 trials=10983 "
    "sha256=cfc16c85a17ef90f307abb4fa760e5e282e3589875a177a332450e52f0f20e11"
)
ORDERED_SUMS = (
    "rows=1542 terms=401328 probes=1701 hits=123,226,271 forced-errors=72,72,74"
)
SIGNED_SPLIT = (
    f"fma=0 {ORDERED_SUMS} sha256="
    "bd77ed48d6706324904a2f39980d80f13d05e3cbaea349df6dde6351fb769737"
)
SIGNED_FUSED = (
    f"fma=3 {ORDERED_SUMS} sha256="
    "708ed97c70db729521387b1f58dee3bba77464d9ece7d6149c66d7617f998cef"
)
SQUARE_MEAN = (
    "rows=1582 lanes=330270 guards=531 hits=1343 fallback=170 unguarded-errors=26 "
    "sha256=5097c993aba0239c35510cadf88c0dac03ddbc67adfa03c94a5004d410444abf"
)

OBSERVED_SCALE = (
    "probes=3795 cases=1591 merged=49 rejected=467 "
    "sha256=e2ecf8cb2d9d742118fa79990af80d43bc79784e3272429f9aa8f0c9cb640088"
)

SOFTMAX_PANELS = (
    "softmax pairs=294932 displaced_thresholds=4 triples=4 winners=1,0,0,1",
    "softmax rows=69928 direct=32123,106,23583,14116 scaled=32129,106,37693,0 changed=3872",
    "softmax denominators=8388608 prev_ties=2574030 prevprev_ties=0 edge_cases=4",
    "softmax external cuts=8 direct=128 scaled=80",
)

# Both project audits in tests/check_audit.py must run the negative controls.
# The real project also plants two defects in proofs of defined C operations.
AUDIT_CONTROLS = (
    "proof coverage rejected a missing root, missing imports on disk and an orphan",
    "the audit found other code for a definition in 9 modules",
)

# These drivers have closed sets of summary lines. Reject extra reports
# even when the transcript already contains every required line.
REPORT_PREFIXES = (
    "ActGate sigmoidf_eq_half ",
    "Reflected ",
    "CheckFrozen ",
    "replaying CheckFrozen",
    "replaying CheckObjects",
    "replaying LeafContracts",
    "ELF contracts checked ",
    "CheckObjects ",
    "LLVM sweep ",
    "softmax ",
    "Native softmax ",
    "Metal gap recorder ",
    "Reference rows=",
    "RN denominators=",
    "Lean matched ",
    "Choice sharing checked ",
    "Shift guards checked ",
    "Conjunction bound ",
    "Accessible masks ",
    "Mixed prior ",
    "Positive masks ",
    "Cube root typed operations=",
    "Cube root checked ",
    "NaN messages ",
    "NaN packet ",
    "T4 joint ",
    "packets cuda-sine ",
    "packets metal-log ",
    "Metal packet record ",
    "CUDA raw word ",
    "CUDA words ",
    "CUDA word record ",
    "CUDA shared reconstruction ",
    "Apple per sweep ",
    "Apple raw reconstruction ",
    "Apple logf raw ",
    "apple-words.gz ",
    "apple-direct.gz ",
    "Port comparator ",
    "Port sweep record ",
    "as-if: the compiler tables ",
    "as-if-real: the compiler tables ",
    "as-if-real: C defines ",
    "proof coverage ",
    "the audit found ",
    "Cube-root shifts checked ",
    "Cube-root shift operand ",
    "Corrected scalar candidate ",
    "Matched 347 calls ",
    "Scalar builds checked ",
    "Scalar comparison archive ",
    "Shift census ",
    "Shift tests ",
    "Shift costs ",
    "Shift layers ",
    "Shift vector optimum ",
    "Shift calls ",
    "Shift vectors ",
    "Shift adaptive ",
    "Shift schedules matched ",
    "Vector policies matched ",
    "Shift decisions matched ",
    "shift controls ",
    "sample entries=",
    "Shift refusals ",
    "all 2^32 words checked for ",
    "AVX-512 sweep covers ",
    "AVX-512 atanhf ",
    "The second reference covers ",
    "Reduction windows rows=",
    "Reduction probes checked ",
    "Norm census 15847419 ",
    "Linux and macOS matched ",
    "Minimum errors on unordered ",
    "Second reference rejected ",
    "Integer boundaries matched ",
    "Lean correction sources match ",
)

# The hard and special words differ across functions. All five samples
# use the same stride. Each list and sample runs on both instruction sets.
VMATH = tuple(
    f"{function} {isa} inputs={count} wrong=0"
    for isa in ("avx2", "avx512")
    for function, size in (
        ("tanhf", 7820),
        ("softplusf", 15985),
        ("cbrtf", 1592),
        ("erff", 26146),
        ("geluf", 15007),
    )
    for count in (size, 4206629)
) + (
    "found: tanhf avx512, work on x, not |x|: 65 words wrong",
    "found: cbrtf avx2, 4/9 for 5/9: 16 words wrong",
    "found: cbrtf avx512, 4/9 for 5/9: 96 words wrong",
    "found: geluf avx512, no tie constant: 8 words wrong",
    "found: geluf avx2, no tie constant: 8 words wrong",
    "found: softplusf avx2, NaN bits lost: 8 words wrong",
    "found: cbrtf avx2, lanes left in the wrong order: 551 words wrong",
    "found: tanhf avx512, one cell for two lanes: 190 words wrong",
    "found: tanhf avx512, tanh_poly: 1262 words wrong",
    "found: softplusf avx512, softplus_poly: 4867 words wrong",
    "found: erff avx512, erf_poly: 4086 words wrong",
    "found: geluf avx512, gelu_poly: 4658 words wrong",
    "found: tanhf avx2, tanh_poly: 1262 words wrong",
    "found: softplusf avx2, softplus_poly: 4865 words wrong",
    "found: erff avx2, erf_poly: 4290 words wrong",
    "found: geluf avx2, gelu_poly: 2446 words wrong",
)

CONJUNCTIONS = (
    "Conjunction bound observations=4140 layers=8 tight=4564 controls=4",
    "Accessible masks sites=0..4 families=65814 closures=2551 equal=30746 strict=35068",
    "Mixed prior mass=26 fixed=60 conjunctions=78 arbitrary=60 depths=7",
    "Positive masks sites=0..4 families=65814 equal=52018 strict=13796 improved=5872",
)

NAN_MESSAGES = (
    "NaN messages small linear=2825 masks=64 minimum=8,5,3,2,2,2,1",
    "T4 joint small linear=2825 masks=64 minimum=8,4,2,2,1,1,1",
    "NaN messages binary32 masks=4294967296 optimal_batch_masks=3520070 prefix=8388608,4194305,2097153,1048577,524289,262145,131073,65537,32769,32769,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,17,17,17,17,17,17,16,8,4,2,1",
    "T4 joint binary32 masks=4294967296 optimal_byte_masks=2476905 batch=32769 low_byte=32768",
    "NaN packet joint=3,3,5 general round trips=9494 rejected certificates=10",
    "NaN packet block round trips=31043 escape headers=11440",
    "NaN packet causal strategies=26888 round trips=20320",
    "NaN packet reduced views=2825 map-budget pairs=17700",
    "NaN packet position trials=100416 invalid codes rejected=6",
    "NaN packet n=32 r=1 parity=1048577 unrestricted=32893",
)

SCALAR_SWEEPS = (
    "Reduction windows rows=238 calls=1996488704 probes=4152 builds=2 small=5542",
    "Reduction endpoints Bessel-singletons=125 trig-final=[-17729,+14943] size=32673",
    "Reduction Bessel window=160/160 table=294/294 shared probes=3 visible=284/320",
    "Reduction trig window=118/119 table=248/248 trig probes=4 visible=225/320",
    "Shift census sites=176 calls=433791696896 outputs=438086664192 before=35 intervals=8 trig=28 joint=92 sha256=4ede927a4dec842117db403239fb5735d567d8488431c693169d266b693db971",
    "Shift tests call messages=24576 all_pairs=15 unsigned=13 signed=14 adaptive=15",
    "Shift tests vector messages=24576 all_pairs=8 unsigned=7 signed=8 adaptive=8",
    "Shift tests conjunction messages=900 all_pairs=13 unsigned=7 signed=4 adaptive=11",
    "Shift costs masks=21 policies=32768 replies=900 subsets=142002 d10=impossible d11=230400 d12=227840 d13=227328 free=227328",
    "Shift layers call sites=15 blocks=15 policies=32768 fixed=475136 flips=475136 scan=475136 depth=15",
    "Shift layers conjunction sites=15 blocks=13 policies=32768 fixed=202752 flips=227328 scan=227328 depth=13",
    "Shift vector optimum policies=32768 replies=24576 seven=4096 eight=28672 questions=258048",
    "Scalar comparison archive entries=101 words=438086664192 shared_destinations=4294967296 sha256=a7607f2f2b170971937bc443f956379471654fe0508bc58decd66f2977b52778",
    "x86-64: 100 functions on AMD Ryzen 9 9950X 16-Core Processor",
    "cuda: 100 functions on Tesla T4, 7.5, 580.82.07",
    "metal: 100 functions on Apple M5 Pro, macOS 27.2.1 (26B131)",
    "neon: 100 functions on Apple M5 Pro, macOS 27.2.1 (26B131)",
    "Port sweep record sha256=1573b6b25f4fc054816a598eb9495ac152508a1d4f5c2da0c487ba941f7f87e1",
    "apple-words.gz batches=25600 sha256=87cc9db4e7138969cc6f7bf018dedf955840944757baefb66e38a576a82db8c3",
    "apple-direct.gz batches=25600 sha256=8cc074e65924d481e02829fc8f948f905553a5877d5fe350ff3c94a0541c8e29",
    "Apple per sweep Metal=429496729600 NEON=1717986918400 different_quiet_words=1509949170",
    "Apple raw reconstruction checked 429496729600 words with a shared 23-bit message",
    "Apple logf raw predictions checked 2155872254 inputs on both processors",
    "CUDA word record Tesla T4, 7.5, 580.82.07 sha256=05034e9d00ea05df0288602c3d043cb459c6cb12aa8e5a7f8ea2cb3b92e3ad8c",
    "CUDA words logf=4294967296 sinf=4294967296 other=98x16777214 NaNs",
    "CUDA shared reconstruction errors batch15=1 batch16=0 low15=0",
    "packets cuda-sine rows=10485697 lanes=335542304 guards=40960 low=1048577 free=32893 drop-positive=32 drop-negative=0 truncate=2",
    "Metal packet record Apple M5 Pro sha256=905ec87902092e962eb74e3d6173338b77740d66f3b323328652f9d09eae2121",
    "packets metal-log rows=10485697 lanes=335542304 guards=40960 low=1048577 free=32893 drop-positive=0 drop-negative=32 truncate=2",
    "Norm census 15847419 rows, 31973523680 calls, 3618773080 wrong after narrowing, 3618773080 host disagreements",
    "Linux and macOS matched plain narrowing on every recorded call, CORE-MATH and both vector paths matched direct rounding",
    "Minimum errors on unordered magnitude pairs from root=231906128 sum=131033992",
    "The second reference covers 64 functions, 274877906944 comparisons, formula=537150154 special=2675966970 nan_block=44791210400 polynomial=179100120420 extreme=42488643232 wave=5284815768 nodes=439787628, integer boundaries=21374173173 ties=2",
    "AVX-512 sweep covers 100 functions at the current sources",
    "AVX-512 atanhf sample=1686 wrong=0 sweep=4294967296 wrong=4 NEON=4",
)

# Bind common output lines to their own target. A successful vector
# comparison must never substitute for a missing scalar comparison.
BY_TARGET: dict[str, tuple[str, ...]] = {
    "vmath": VMATH,
    "vmath-record": ("all 2^32 words checked for 10 kernels at the current sources",),
    "actgate-ir": (
        "ActGate sigmoidf_eq_half cuts=b43fffff,33c00000 shared_freeze=1 boundaries=4 rejected=7",
    ),
    "tpu-text": (
        "kernels/tpu/hlo: 2 texts, 39964 lines, as written",
        "refused: substitute an omitted function, 1 of 1",
        "refused: hide a control by changing the size, 1 of 1",
        "refused 376 of 376 changed reports",
    ),
    "ptx64-text": (
        "math64/library: 7507 instructions as tracked",
        "math64/memory: 31 instructions as tracked",
        "math32/library: 67462 instructions as tracked",
    ),
    "ptx64-record": (
        "Tesla T4 sm_75: 38 functions on 40813631597 inputs, 100 on all 2^32 words, 752 of 762 blocks ran",
        "compiled, but not run: sm_120 sm_80 sm_89 sm_90",
    ),
    "adamw-reference": (
        "saved.theta 637d024c332f9f5d",
        "saved.m 85a1e16b120a71a8",
        "saved.v c268794a9bb1e6ee",
        "continuous.theta ae5ca3912830072f",
        "continuous.m 65a24f91eee85b98",
        "continuous.v 8a5266090e1240bf",
    ),
    "softmax-sweep": (
        *SOFTMAX_PANELS,
        "softmax shifted=2139095042 ties=855638018 second=1283457024 prev=12582912",
        "softmax shifted bands=855638018,12582912,6291456,4194305,3145728,2097152,2097153,2097153,1250951165",
    ),
    "softmax-check": (
        *SOFTMAX_PANELS,
        "Native softmax width=49152 unit_rows=74 checked_lanes=3637248 calibration direct=77,28 scaled=77,77 word_changes=16540,16495",
    ),
    "apple-controls": (
        "Metal gap recorder rejected 10 host faults, replayed 2 layouts with 3 rows each in 2 orders",
        "Reference rows=625 switches=139 sha256=15c48c539c688ed0245ef4a785f155bd0ff54c414038489bd7f65aeece8bf2ac",
        "RN denominators=8388608 direct_ties=2574030 scaled_ties=0 sha256=0d1f394c8e5686b0174286d652d38f743a7e9ddbda31eba935a71910a6eb4f07",
    ),
    "observation-oracles": (
        *NAN_MESSAGES,
        "Replayed 16 arithmetic counterexamples with exact rationals",
        *CONJUNCTIONS,
        "Shift guards checked 256 mask families, 71586 fixed suites against literal verdicts",
        "Call contracts, 1024 pairs, 25 total refinements, 88 input swaps, 56 missing inputs, 171 hidden aborts",
        "Choice sharing checked 40071 relation splits, 4800 threshold splits, 80910 spectra, 19913 valid of 284477 pruning cases",
        "Line visibility passed 820 layouts, 397928 final states, 24506 impulses, 1785 interval families, 24795 targets, two shifts, five counterexamples and 9 negative controls",
        "Line identification passed n=1..8, depths 0/1/2/2/3/3/3/3, 255 target probes, 43690 responses, 3280 adaptive states, 5295 fixed states and 11 negative controls",
        "Line storage checked 102374 rows, 101238 outputs, largest fiber 10, 510 strips, 116528 layouts, 63 unsafe strips, 8634 whole-page inversions",
        "Line tradeoff passed 1680 adaptive budgets, 1524 fixed sets and 37176 residual budgets on 13116 answer classes, early advice 44+20",
        "BF16 FMA: 55 messages, 1485 collisions, 312822 threshold probes",
        (
            "BF16 FMA with rounded product: 3 messages, 3 fixed-factor collisions, 261120 finite probes, "
            "26370 errors without the message, 542 without the product test"
        ),
        "BF16 FMA with one-bit reply: 54 previews, 1431 conflicting pairs, 312822 threshold probes",
        "BF16 FMA preview frontier: 54 block widths, 3538944 reply entries, 1618 witness observations, 26289 small subsets",
        "Guard thresholds passed 278974 cases, 1275990 centers, 6 targeted maps, the n=3 cutoff and 17 negative controls",
        "Softmax, 8 gap cuts, 777 denominators, 16 symbolic trees, 84 three-class cases",
        "Softmax prefixes with subtotal, 1/1/5 messages at lengths 0/1/2, all (m+1)(m+2)/2 index pairs at lengths 3 to 12",
        "Softmax, 450 fixed-subtotal prefixes, 13096 pairs separated, 2801 prefixes over seven gaps, 254 suffix switches",
        "Softmax guard, 2634 peaks, 67674 index assignments per construction, lengths 2 to 6",
        "Softmax guard, 84 ternary groupings, 8 external cuts, midpoint and parity controls",
        "Readout, 236 traced and 16 plain output rows, 74 distinct, 2 wrong modes rejected",
        "Unit scale, peak certifies 6 first and 68 final rows including 4 plain finals, minimum earlier gap 200 * 2^-19",
        "Synthetic '[xd', mask 3, 49152 logits divided by 2^16 and 2^17, winners 77 and 28",
        "Head queries checked 9330 boxes, 111110 inputs, 3368420 subsets, 1597200 index certificates",
        "Minimum weighted costs for m=1 through 7 6 11 18 32 50 72 98",
        "Head query optima on 9330 boxes, 7654 admit an optimal deterministic tree on every input, 4724 sharper randomized bounds",
        "Head query support checked 1559 boxes, 2624 undominated cost vectors, 21362 pairs and 416225 box-budget combinations",
        "Head surveys checked 9330 boxes, 111110 inputs, 271190 paths, 9944 strict improvements and 2624 undominated cost vectors",
        "Head resume checked 9330 boxes, 111110 inputs, 1379 shorter zero-weight score paths, 9944 shorter surveys, 2624 undominated vectors and 580 weak contexts",
        "Head star checked 1740 cells, 2952 winner cases, 1080 product laws on the grid, q=2..5 lower families, 5/192 saving, 5 conditional tests and 42 optima",
        "Weighted head queries checked 1559 boxes, 133587 cost assignments (21221 with zeros), 1110900 inputs and 152926 tree minima, 203 pair criteria and 2024 triples",
        "Weighted head support checked 69 rival profiles, 10954 order pairs, 280 priced boxes (5150 inputs, 1180 tree vectors) and 3 three-tree optima",
        "Robust head queries checked 50580 boxes, 1650100 score-price cases, 53311 tree minima and 1270 fixed-mass comparisons",
        "Head price feedback checked 65 boxes, 67276 score-price inputs and 271 adaptive tree minima",
        "Head price menus checked 13 policies, 65928 score-price inputs, 14 adaptive tree minima and 142 two-rival ticket minima",
        "Qwen summaries, 16 inputs, 64 probes with free decisions then descending upper rank, resumed mixture expected probes between 2689/42 and 274153/4123",
        "Qwen summaries, expected saving over the earlier tuned mixture on the same inputs between 0 and 6782/12369 probes in total",
        "Head policy support checked 4088 inputs for q=2..10, 1161 smaller supports for q=2..4 and 24566 equal-ticket multisets",
        "Qwen summaries, 16 inputs, 164 uniform score probes, 66 center, 66 minimum for index and score, 64 minimum for index alone",
        "Qwen interval summaries, 6 sharper worst-case ratios, held-split-3 6/5, rival-count bound 16/13",
        "Qwen summaries, tuned policy expected probes between 13938/217 and 823756/12369",
        "Synthetic 16-bit rank buckets on 74 archived rows, 142 score probes, 136 index probes, 6 decisions free",
        "Synthetic rank intervals, 6 free boxes, 68 with worst-case ratio 3/2",
        "At 16 hidden bits all 6 free decisions are first positions, 0 of 68 final decisions free, 136 score and 136 index probes on finals",
        "Hidden bits 12/15/16/17, score/index totals 110/72 142/136 142/136 152/152, free final decisions 32/0/0/0, free plain finals out of 4 are 1/0/0/0",
        "Plain bounds for '[xd', 62/62 other final winners correct, 0/62 vectors enclosed, 938932/3047424 scores outside, 60 rows outside at h or rival, 6 at the probed rival",
        "Plain bounds for '.\"l', 2/2 other final winners correct, 0/2 vectors enclosed, 34507/98304 scores outside, 0 rows outside at h or rival, 0 at the probed rival",
    ),
    "observations": (
        "Lean matched 33410 line certificates, digit images, replies and decoded partitions",
        "Lean matched 5376 mixed image, pulse and parity traces and 64 early messages",
        "Lean matched 65794 conversions, 1485 BF16 collisions, 5960 packed blocks, 108 point tables and guard trees, 111110 triples of index searches",
        "Lean matched 1645 BF16 product decodings and 88830 preview exchanges",
        "Lean matched 133 softmax rows, 560 prefixes, 208 external denominator decisions, 1183 mask pairs and 288 tiled reductions",
        "Lean matched 22252 fixed-price and 11110 robust mixtures, probe traces, costs and step allowances",
    ),
    "oracle-math64": (
        (
            "math64 mpfr programs=49 inputs=271068234 calls=0 "
            "sha256=bf1dcb0edf90540cd9cc175bfb76c0d8971c8a917edb0a06dce8639354ff2c39"
        ),
    ),
    "oracle-math64-defects": (
        (
            "math64 defect detected=531 "
            "sha256=16b9b31e3eae003c9c73a546166d22b649f534f5d673aa61fa983450d9e7e61e"
        ),
    ),
    "oracle-math64-sanitize": (
        (
            "math64 sanitized programs=49 inputs=271068234 calls=0 "
            "sha256=bf1dcb0edf90540cd9cc175bfb76c0d8971c8a917edb0a06dce8639354ff2c39"
        ),
        (
            "math64 undefined detected=64 "
            "sha256=c77579e27eb2ebaf846ce929d48b7be02eabcb11e813c4671670eb75f649c505"
        ),
    ),
    "oracle-math64-modes": (
        (
            "math64 environments programs=38 inputs=259658840 calls=1613414576 "
            "sha256=ae68560af674b35e1d381a4778a3e3054ea390a5dcee3d4a7c7cdaf67bf7ccbe"
        ),
        (
            "math64 modes detected=8 "
            "sha256=4c48a5435d2c162f7c640cf0369e1c285def54fd36521167726dbfcc81f1daff"
        ),
    ),
    "oracle-mode-controls": (
        "Mode controls checked 16 calls and rejected 4 driver faults",
        "Watchdog checked the idle cutoff, public mode and helper input",
    ),
    "vmath-lane-controls": (
        "Vector math controls rejected 8 coverage faults across AVX2 and AVX-512",
    ),
    "oracle-vector-controls": (
        "AVX-512 sweep controls accepted distinct quiet NaNs and rejected 11 faults",
    ),
    "scale-sources": (
        "CUDA science source rebuilt from three headers and rejected byte and dependency drift",
    ),
    "scale-portable": (f"Observed RMS portable {OBSERVED_SCALE}",),
    "scale-avx2": (f"Observed RMS avx2 {OBSERVED_SCALE}",),
    "scale-avx512": (f"Observed RMS avx512 {OBSERVED_SCALE}",),
    "ordered-llvm": (
        (
            "Ordered LLVM x86-64 declined=102 empty=1 fast=1151 slow=68 replay=492 forced-errors=32 "
            "sha256=57590dd2977258a256d1f7cb4eeac83111998ecdb5c49bb08dd6eda944ec6a68"
        ),
    ),
    "signed-llvm": (
        (
            "Signed LLVM x86-64 declined=128 paths=[[1, 31, 123, 191], [2, 62, 226, 306], "
            "[2, 62, 271, 265]] forced=[72, 72, 74] contraction=4 rows64=45 "
            "sha256=7d9b813f9c3ee15848338ccce3113f122512570c181f04b1566d62bacb140f6e"
        ),
        "Ordered headers verified SSE2 and rejected x87 with Clang and GCC",
        "Ordered targets checked both plugin orders and declined x87",
    ),
    "signed-portable": (
        f"Ordered sums portable {SIGNED_SPLIT}",
        "Ordered sums rejected trace, forced result, decision, NaN and framing mutations",
    ),
    "signed-avx2": (f"Ordered sums avx2 {SIGNED_FUSED}",),
    "signed-avx512": (f"Ordered sums avx512 {SIGNED_FUSED}",),
    "mean-portable": (
        f"Ordered mean portable {SQUARE_MEAN}",
        "Ordered mean rejected endpoint, tree, NaN, output and length mutations",
    ),
    "mean-avx2": (f"Ordered mean avx2 {SQUARE_MEAN}",),
    "mean-avx512": (f"Ordered mean avx512 {SQUARE_MEAN}",),
    "reciprocal-cycle": (
        "Reciprocal cycles checked half, float and double chains and rejected a changed cutoff",
    ),
    "sq-portable": (
        f"Ordered squares portable {ORDERED_SQ}",
        "Ordered squares blocked the empty-row overread at the guard page",
        "Ordered squares rejected split wrap odd ties boundary bypass",
    ),
    "sq-avx2": (f"Ordered squares avx2 {ORDERED_SQ}",),
    "sq-avx512": (f"Ordered squares avx512 {ORDERED_SQ}",),
    "oracle-thread-errors": (
        "Thread completion, reuse, cross-wiring, early return and cancellation checked",
        "Scalar driver rejected launch and join errors before totals",
        "LLVM reciprocal root driver rejected simulated success with zero workers",
        "LLVM sweep controls rejected a missing report and a last-worker mismatch",
        "LLVM sweep controls rejected different and out-of-range array counts",
        "LLVM sweep controls rejected short, repeated, missing and misplaced inputs",
    ),
    "pin-decoded": (
        "PinMerge Lean, row and flag probe slices matched, mutation rejected for both programs",
    ),
    "pin-status": (
        "PinMerge MXCSR blocked 1.0 with invalid vs 1.0 without",
        "PinMerge slice cases=3112960 clean-status differences=16352 all signaling",
    ),
    "nv-byte-objects": (
        "NV Q8 byte and prefetch objects, both layouts and displacement faults checked",
    ),
    "byte-lookup-llvm": (
        "ByteLookup 434 of 864 programs, 105 guards, three widths, Clang disassembly",
    ),
    "pin-mir": (
        "PinMerge preserved the Clang status observer on a finite seed",
        "PinMerge rejected shared constant drift with unchanged instructions",
        "PinMerge MIR controls and two VEX source edits verified without SIMD execution",
    ),
    "grid-scale": (
        "grid-scale restored=1679735 lost=1877515",
        "grid-scale flags=0000 last=115",
    ),
    "grid-scale-mx": (
        "grid-scale restored=1679735 lost=1877515",
        "grid-scale flags=0000 last=115",
        "grid-scale flags=0040 last=92",
        "grid-scale flags=8000 last=92",
        "grid-scale flags=8040 last=92",
    ),
    "nvfp4-scope": (
        "NV Q8 MXCSR scopes checked with missing-call controls (Clang and GCC, no execution)",
    ),
    "nvfp4-portable": (
        "NV Q8 positions portable 576 a42acaaf9e35d3c5dc53bf727703bd1ebc499a3e9cfe407a6784a3621d1a80fd",
        "NV Q8 split controls 1744 872 29 c72f3ffeeec456c5ca365ea463ba7d7608518f6c24ab269b3d136bac2f5c4f83",
        "NV Q8 peak 41585 38fb180ae8fec44c402cdc365e90db5bcba6aa886b3d6d57696bd0e91c45602f",
        "NV Q8 fusion 1744 0 bb0c5e936fe06260f050fc90a557ccb83dfc622e83a45461ce13429875c90c30",
        "NVFP4 88 cases, 1711872 lanes, sha256 49d5adde5b2c8accce2dcf1349f03bb5d08a180db1bc923676ca6192ec4ffecd",
        "NVFP4 portable cases=88 rows=1664 narrow=34 selection=e36a3feed43d4b1951debc3e00d319ca9a8b6767754b2d18e9e92e65fcea4a40",
        "NV Q8 portable exact trees and 4031488 scale pairs 529e78644a7741b58f60c50d67cc4a8295e0a8ab55e8b28a4dc6583b73c6d08f",
    ),
    "nvfp4-vnni": (
        "NV Q8 positions vnni 576 a42acaaf9e35d3c5dc53bf727703bd1ebc499a3e9cfe407a6784a3621d1a80fd",
        "NVFP4 vnni cases=88 rows=1664 narrow=34 selection=e36a3feed43d4b1951debc3e00d319ca9a8b6767754b2d18e9e92e65fcea4a40",
        "NV Q8 vnni exact trees and 4031488 scale pairs 529e78644a7741b58f60c50d67cc4a8295e0a8ab55e8b28a4dc6583b73c6d08f",
    ),
    "inkling-portable": (
        "Inkling finite half steps and nonmonotone boundary controls passed",
        "Inkling state schema, transplant masks and malformed input controls passed",
        "Inkling CPU projection replay rejected changed codes and split arithmetic",
        "Inkling observer, consumed routes, bit differences and walk controls passed",
        "Inkling synthetic weight controls rejected corrupt headers, layouts, scales and slices",
        "Inkling expert controls checked inputs, routes, pair reduction and final scale",
        "Inkling measurement controls checked logit bits, consumed IDs, bracket and capture pins",
        "Inkling carry controls split K, V, recurrent and retained edits across a stride change",
        "Inkling recorder paired each expert observer with its own intervention and CPU donor",
        "Inkling RMSNorm controls checked rounding gaps, aliases, frame coverage and shared rows",
        "Inkling synthetic RMSNorm record matched two orders and three integer and MPFR references",
    ),
    "page-order": (
        "paged basis pages=1..65 cases=8320 words=1064960 errors=0",
        "paged single head pages=1..32 live=1..32 cases=1024 errors=0",
    ),
    "attention-isa": ("Attention headers compiled for AVX-512F without DQ or VNNI",),
    "residual3": (
        "Split norm correction rejected unsorted residual shortcuts and false ties",
    ),
    "hypot-midpoint-scalar": (
        "pairs=92772 record_sha256=67a4b2941fb72a7d8b69f032ef818f1f4897b58e8ce7b6290d8b97b3c751ea22",
        "midpoint checked=92772 wrong=0",
    ),
    "reduction-windows": (
        "Reduction probes checked 4152 replies per build with 2 builds and 10 typed source controls",
    ),
    "norm-cells": (
        "Norm census matched 713 hits, 636 ties and 34 errors at precisions 3 to 10",
        "Norm readers and MPFR rejected 6 malformed tables",
    ),
    "norm-cells-live": (
        "Norm cross-check matched 713 hits, 636 ties and 34 errors",
        "Norm kernels checked 22056 calls plus 512 mixed lanes and rejected 13 faults",
    ),
    "norm3-vectors": ("build/norm3.vectors: OK",),
    "norm3-scalar": ("norm3 simd=0 triples=105402 decisions=25714090 wrong=0",),
    "norm3-avx512": ("norm3 simd=1 triples=105402 decisions=25714090 wrong=0",),
    "rsqrt-split": (
        "midpoint squares=8388608 low=3190221 adjacent signs=16777216 wrong=0",
    ),
    "wide-root-text": (
        "as_if_wide_root8: 41 bytes, SHA-256 12a14d75333e5ba915f5cc850d90195d3b5d891d72d7ad8c5f5dc54b790ae4d6 (Lean, build/wide-root-x86_64.o, 1 linked + mapped)",
        "as_if_wide_parallel8: 47 bytes, SHA-256 ce3ca5e927eccb1aa829e57fd86d337509cd1718d08eead7ad23efb3f53d52f3 (Lean, build/wide-parallel-x86_64.o, 1 linked + mapped)",
        "serial and parallel wide root AVX-512 positive finite=25167855 integer failures=0",
    ),
    "direct8": (
        "direct8 seeds=16777216 bound=6/16384 errors=0",
        "direct8 tail words=11220 guard errors=0",
        "rsqrt direct8 [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0",
    ),
    "direct16": (
        "direct16 seeds=16777216 bound=1/16384 errors=0",
        "direct16 tail words=11220 guard errors=0",
        "rsqrt direct16 [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0",
    ),
    **{
        name: (
            f"{name} unlifted VRSQRTPS control rejected",
            f"{name} tail words=11220 guard errors=0",
            f"{name} seeds and refinements=16781292 subnormal=4 errors=0",
            f"rsqrt {name} [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0",
        )
        for name in ("unscaled8", "unscaled16", "converted8", "subtracted8")
    },
    "direct-mpfr": (
        "x=3fed3230 g=3f3c0050 y=3f3c0ec6 z=3f3c0ec8 q=3f3c0ec9",
        "MPFR inputs=16777216 min=5034742*2^-73 x=403a18e3 hard=51 seeds=380427 failures=1",
        "MPFR cubic=463483 witnesses=1/1 shifted=77245 optimal=111503 edge=1/3 late=371 RNmiss=3",
        "MPFR boundary outside +1/1/1 -0/0/0",
        "MPFR endpoints matched, six adjacent cuts failed, linear losses=9 parallel 3/8 losses=3",
    ),
    "direct-correction": (
        "build/direct-correction.log: OK",
        "direct correction inputs=16777216 errors[-2..2]=0,0,0,0,3",
    ),
    "force-sample": (
        "Linear probes rejected 1152 forbidden pairs from 767 inputs and 1143 from 762 normals",
        "Direct force CPU sample complete",
        "build/force-sample.vec: OK",
        "T4 force CPU sample matches all 12 GPU frames",
    ),
    "direct-oracle": (
        "Raw seed and refinement checks crossed 79980 MPFR boundaries",
        "Direct integer CUDA test oracle matched MPFR and rejected adjacent output mutations",
        "Direct census staged=556013448 minimum-gap=5034742 A=24392134 j=9838750",
        "Direct and force transfers rejected stale, ambiguous, corrupted and incomplete artifacts",
    ),
    "direct-seeds": (
        "midpoint cover checked 107 hits in 35854 rows",
        "rejected 107 false empty strips and 6 malformed covers",
        "cubic neighbors=102 coeff=800001..bfffff",
        "shifted radius=2^-14 pairs=77245 coeff=8290d3..92e9a2",
        "shifted radius=max-open pairs=111497 coeff=927a52..92e9a2",
        "directed pairs=380427 wrong=1 b=5043",
        "up pairs=371 coefficient=896c6e..9b5b96",
        "parallel pairs=371 coefficient=d3700c..e7f881",
        "serial pairs=371 coefficient=c00001..e130ed",
        "affine obstruction verified for three pairs and four rounding modes",
    ),
    "rsqrt-cr": (
        "rsqrt avx512 [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0",
    ),
    "rsqrt-cr-scalar": (
        "rsqrt scalar [1,4)=16777216 normal probes=4064 mixed=20 integer failures=0",
    ),
    "llm-spirv-strict": (
        "Strict SPIR-V verified 9 binaries, 37 fused sites and valid negative controls",
    ),
    "x86-text": (
        "as_if_bf16: 39 bytes, SHA-256 f13107320fd2059bf7d3e0b0b5b6124e8914d1c7f4481b058149fd46e69d61fc (Lean, build/bf16-x86_64.o, 1 linked + mapped)",
    ),
    "dot-text": (
        "as_if_bf16_4x2: 660 bytes, SHA-256 8ed5e282d75dba7704ca7b32d12b80a5f205c0e726861d6cf75d297a4eef00f7 (Lean, build/dot-x86_64.o, 2 linked + mapped)",
        "as_if_bf16_4x2_narrow: 649 bytes, SHA-256 631df13735dd152706074f4334d892c1bf8871d6cb635407acae3aed568bca7b (Lean, build/dot-narrow.o, 2 linked + mapped)",
    ),
    "row-text": (
        "as_if_bf16_row: 316 bytes, SHA-256 dbdde472aec78b02ead9645ca3e6275cdf6537b0c99730cce258f2eb8483fea9 (Lean, build/row-x86_64.o, 3 linked + mapped)",
        "as_if_bf16_masked: 434 bytes, SHA-256 3cda4a07688eccbf0df103b9062f1cee75c50b370d0d354192979bae259a352a (Lean, build/row-masked-x86_64.o, 3 linked + mapped)",
    ),
    "packed": (
        "Packed: 7 paths, guards/assembly overlap 0..257, 393217 probes × 16 MXCSR modes passed",
    ),
    "packed-isa": (
        "x86: 2559 calls per BF16 row matched state, frame and return, 70272 original and 15837 masked decoded rereads, 51 mutations rejected",
    ),
    "proof-coverage": AUDIT_CONTROLS,
    "proof-real": (
        "as-if-real: C defines every operation of 38 functions",
        "Cube root checked 10 equal-word guard changes, their passing controls and 2 uninitialized reads",
        "Shift decisions matched 21 merged masks in Lean and rejected 3 changes",
        "Shift schedules matched 3 Lean strategies and rejected 3 branch swaps",
        "Vector policies matched 6 traces and 12 Lean paths, separated 6 hidden edits and 6 mode swaps",
        *AUDIT_CONTROLS,
        "the audit found a proof of defined C with a hypothesis and one that is missing",
    ),
    "portable-objects": (
        "ELF extraction, recipe coverage and negative controls passed",
        "ELF contracts checked 94 byte statements and 42 decoded lists, 44 final returns, rejected 6 wrong links",
        "replaying CheckObjects with --fresh",
        "CheckObjects rejected 5 altered theorem statements",
    ),
    "frozen-proof": (
        "Reflected 68 scalar filters and rejected 204 verified IR edits",
        "CheckFrozen audited 68 original and 32 split refinements and 4 split evaluations",
        "replaying CheckFrozen with --fresh",
        "CheckFrozen rejected 5 altered theorem statements",
    ),
    "bfone-cross-replay": (
        "CheckBFOne: audited 5 certificates and 4 helpers",
        "CheckBFOneRow: audited 2 certificates and 0 helpers",
        "CheckBFPack: audited 6 certificates and 4 helpers",
        "CheckBFPackRow: audited 4 certificates and 0 helpers",
    ),
    "bench-test": (
        "Passed 116 synthetic diagnostic controls.",
        "Verified one edit site for each of 175 defects in memory.",
        "python3 -BO benchmarks/unit.py",
        "Benchmark unit coverage complete",
    ),
    "oracle-filters": (
        "92 scalar and Metal dictionaries, 6 CUDA, 3 JAX. All stored pairs and filters match.",
        "Lean correction sources match 4 modules, 44 tables and 1081 applications",
    ),
    "oracle-second": (
        "117496 corpus rows agree, 1521 planted errors caught in 64 functions",
        "Second reference rejected 15 faults in coverage, margins and NaN handling",
        "Integer boundaries matched 187716 cases for 12360 inputs, 2 exact ties",
    ),
    "oracle-scalar-sample": (
        "Scalar builds checked 101 entries x 65536 inputs, 74 polynomial calls, 19 controls",
        "Matched 347 calls to 10 aborting sanitizer handlers and rejected four changes",
        "shift controls 135168, 9 faults rejected",
        "sample entries=101 sites=176 traces=419 batches=36 witnesses=43002",
        "Shift refusals policies=32945 words=8 calls=26619560 replies=24576 deletions=12288,12288,4096,8192,12288,12288,12288,6144 controls=3",
        "Shift calls policies=32768 replies=24576 calls=475136",
        "Shift vectors policies=32768 replies=24576 seven=4096 words=258048 calls=26062848",
        "Shift adaptive policies=32768 replies=900 d11=230400 d12=227840 d13=227328 calls=69242368",
    ),
    "oracle-scalar-regression": (
        "binary32 lanes=1",
        "checked=188 wrong=0 signaling_outputs=0",
        "Historical witnesses=74 panel words=99264 wrong=0 signaling_outputs=0",
        "exp2(+x)=3f804385 score=bcf3a937 exp2(score)=3f7ac6b1 denominator=3ffd6358 P[1,0]=O[1,0]=dV[0,0]=3efd5c74",
    ),
    "oracle-vector-regression": (
        "AVX-512 atanhf packets=4 words=64 wrong=0 planted=1",
        "binary32 lanes=16",
        "checked=188 wrong=0 signaling_outputs=0",
        "Historical witnesses=74 panel words=99264 wrong=0 signaling_outputs=0",
    ),
    "oracle-lean-source": (
        "101 functions, 53 helpers and 382 tables",
        "Cube root typed operations=74 current=0 former=1 signed left shifts",
    ),
    "oracle-lean-source64": (
        "66 headers and 38 public functions",
        "lean_core64 unit coverage complete",
    ),
    "oracle-lean-defined64": (
        "conditions of 66 headers",
        "lean_defined64 unit coverage complete",
    ),
    "oracle-lean-core": (
        "18 operations agree with C on 17412 operands",
        "100 functions agree with C on 456 words each",
    ),
    "oracle-lean-core64": ("27 operations and 38 functions agree on 4570 triples",),
    "oracle-cbrt-shift": (
        "Cube-root shift operand negative on 2130706430 of 4278190078 nonzero finite words",
        "Cube-root shifts checked 1108 endpoints and rejected the signed shift at 0.5f",
        "Corrected scalar candidate reproduces the oracle object c451b5fbf8b1944c8b70fccdcb3dde745e31fe2269a7e2142562668718d1f525",
    ),
    "oracle-port-controls": (
        "Port comparator checked 18 ordered pairs including identical signaling NaNs",
        "CUDA raw word classifier checked 18 synthetic rows on the CPU",
    ),
    "evidence-math": (*SCALAR_SWEEPS, *CONJUNCTIONS, *NAN_MESSAGES),
    "oracle-coverage": (
        *SCALAR_SWEEPS,
        "apple_direct unit coverage complete",
        "cuda_words unit coverage complete",
        "scalar_record unit coverage complete",
        "second_record unit coverage complete",
        "norm_record unit coverage complete",
        "reduction_record unit coverage complete",
        "vector_fault unit coverage complete",
        "shift_record unit coverage complete",
        "shift_costs unit coverage complete",
        "packet_record unit coverage complete",
        "raw comparisons=429496729600 ledger=f7170071aa25e668450da5e38a3c971e4ae2f2e4cd49a3aa1612867e407f47ae",
        "Matched reviewed source chain",
        "sweep unit coverage complete",
        "individually complete ledgers for 100 of 100 functions, index=1d0b4b6cd6f4dffd38a5c165456aebce47a01fefcdaf0ed45450ecf9daa392ef",
    ),
    "one-plus": (
        "dropping the mass and step limits gave false accepts 516 405",
        "OnePlus boundaries checked 196810 records sha256=2268420a8f28a9f292f09be4a2796d1d1c157aec2e8d8354c1c6ae933bead3af",
    ),
    "expf-ledger": (
        "Exponential ledger 4294967296 words x 2 layouts x 2 compilers sha256=b3a48354b20ad2ac0599fd518b9994c83ff863814fa4e4cce020dcd585fd9c35",
        "Rejected changed dispatch, mask, interval, method, rounded and host results",
    ),
    "expf-panel": (
        "Exponential x86 panel 9744 inputs sha256=4692a64b882f245f0e01793d15f728fb1c2569019404d81fab319f23b8485f6d",
        "Exponential panel rejected split residual, coefficient change and signaling NaN",
    ),
    "expf-design": (
        "Exponential degree certificates 10 8 7 6 6 5 data=022ad83f58c8c2d150f148ff9b8672f40179134d6007b95faf872ca195c6c029",
        "MPFR confirmed 90 distinct exponential witnesses and all scales",
        "Rejected changed target, sign, weight, scale and incomplete exponential systems",
    ),
    "loss-orders": (
        "Loss controls matched MPFR real intervals and both rounded operation orders",
    ),
    "oracle-compare-control": (
        "Raw comparator rejected signed zero, ULP, NaN, last word and environment changes",
    ),
    "oracle-trace": (
        "Oracle trace checked 2402 integer powers by exact division",
        "Oracle trace resolved five binary64 midpoints and five activation controls",
        "Oracle trace preserved five FP32 verdicts across unresolved binary64 ties",
    ),
    "smol-law": ("joint unit coverage complete",),
}


# Independent of the Make inventory and of the predicate counts in the C
# drivers. A successful comparison of a constant does not imply a rewrite.
SWEEPS = {
    f"{name}-native": count
    for count, names in (
        (6, "rsqrt"),
        (8, "atan sigmoid tanherf"),
        (
            10,
            (
                "acosh asinacos asinhatanh besseli besselk erfc erfinv exp10log10 "
                "exp10m1log10p1 exp2m1log2p1 expm1log1p lgamma logit normcdf rcbrt "
                "sinhcosh softplus"
            ),
        ),
        (12, "charbonnier expint gaussian invtrigpi lambertw trigamma"),
        (16, "cardinal century dist prob"),
    )
    for name in names.split()
}


def sweep_receipts(name, count):
    constant = int(name == "exp10log10-native")
    double = int(name == "rsqrt-native")
    inputs = 1 << 32
    reports = (
        f"LLVM sweep {name} transformed={count - constant} constant={constant} f64={double}",
        f"LLVM sweep {name} inputs={inputs} kernels={count} comparisons={inputs * count}",
    )
    if double:
        return (*reports, f"LLVM sweep {name} binary64 edges=14")
    return reports


BY_TARGET.update({n: sweep_receipts(n, k) for n, k in SWEEPS.items()})
