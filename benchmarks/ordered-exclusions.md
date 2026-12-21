# Ordered compiler trial exclusions

Two full forward sessions at `1f567dc636534e251f6180810def388b61c95415`
failed the [accounting checks](paired_evidence.py) after the final
comparison. Both used the same compiled artifacts as the accepted
forward session. These exclusions apply to all rows and seeds. The
table lists every logical CPU beyond the 80 ms limit on cumulative
tick discrepancy. The counter frequency is 100 Hz. Cause unresolved.

| Attempt | Elapsed ns | Logical CPU | Total ticks | Busy ticks |
|---|---:|---:|---:|---:|
| 1 | 78,216,453,548 | 1 | 7811 | 16 |
| 2 | 78,661,619,406 | 5 | 7855 | 15 |
| 2 | 78,661,619,406 | 21 | 7857 | 12 |

The deterministic encodings of the excluded data were retained locally
with these SHA-256 digests.

| Attempt | Excluded archive |
|---|---|
| 1 | `2da70d2246414a1463d63335a976f8c48d7d7d3e76e0041f63855fd4b7d2e137` |
| 2 | `06c6f9016859803e3fbf883a287764a6b510b67a06c667d7eb250b42cb0e1f33` |

The [original rule](ordered-plan.md) requires repeating the whole
layout. The next forward and reverse runs passed without changing
the schedule, limits or binaries. The [mutation test](test_ordered_evidence.py)
also changes an unused core's total to exercise this failure path.
