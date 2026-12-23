"""Write one wrong copy of a pass for each planted defect: OUT/NAME/PASS.cc.

usage: defects.py FOLDER_OF_THE_PASSES OUT
The text to replace must occur exactly once, or the script stops. check.py must catch every one.
"""

import sys
from pathlib import Path

SORT, SCATTER = "sort_rewriter.cc", "scatter_determinism_expander.cc"
DEFECTS = {
    "key-order": (
        SORT,
        "for (int64_t i = keys.size() - 1; i >= 0; --i) {",
        "for (int64_t i = 0; i < keys.size(); ++i) {",
    ),
    "key-not-gathered": (
        SORT,
        "if (permutation != identity) {",
        "if (false) {",
    ),
    "permutation-restarts": (
        SORT,
        "/*dimension=*/0, {key, permutation},\n        sort_op->GetModule()",
        "/*dimension=*/0, {key, identity},\n        sort_op->GetModule()",
    ),
    "unstable-accepted": (
        SORT,
        "if (!sort_op->is_stable() ||\n      sort_op->operand(0)",
        "if (sort_op->operand(0)",
    ),
    "values-not-gathered": (
        SORT,
        "results.push_back(is_identity\n",
        "results.push_back(is_identity || operand != sort_op->operand(0)\n",
    ),
    "wrong-dimension-restored": (
        SORT,
        "sort_op->operand(i)->shape(), sorted, inverse));",
        "sort_op->operand(i)->shape(), sorted, permutation));",
    ),
    "not-transposed": (
        SORT,
        "HloInstruction::CreateTranspose(shape, operand, permutation)));",
        "HloInstruction::CreateReshape(shape, operand)));",
    ),
    "conversion-dropped": (
        SORT,
        "for (const HloInstruction* operand : inst->operands()) {\n        operands.push_back(self(self, operand));",
        "for (const HloInstruction* operand : inst->operands()) {\n        while (operand->opcode() == HloOpcode::kSelect) operand = operand->operand(2);\n        operands.push_back(self(self, operand));",
    ),
    "size-limit-off-by-one": (
        SORT,
        "size < kMinSizeForSortPerKey)",
        "size <= kMinSizeForSortPerKey)",
    ),
    "size-limit-one-early": (
        SORT,
        "size < kMinSizeForSortPerKey)",
        "size + 1 < kMinSizeForSortPerKey)",
    ),
    "segment-limit-off-by-one": (
        SORT,
        "if (segment_size < kMinSegmentSizeForTranspose) {",
        "if (segment_size <= kMinSegmentSizeForTranspose) {",
    ),
    "segment-limit-one-early": (
        SORT,
        "if (segment_size < kMinSegmentSizeForTranspose) {",
        "if (segment_size + 1 < kMinSegmentSizeForTranspose) {",
    ),
    "few-segments-accepted": (
        SORT,
        "/ segment_size < kMinSegmentsForTranspose) {",
        "/ segment_size + 1 < kMinSegmentsForTranspose) {",
    ),
    "segments-off-by-one": (
        SORT,
        "/ segment_size < kMinSegmentsForTranspose) {",
        "/ segment_size <= kMinSegmentsForTranspose) {",
    ),
    "key-memory-off-by-one": (
        SORT,
        "if (size * 4 * (key_bytes + 4) >= kMaxSortMemoryIncreaseBytes) {",
        "if (size * 4 * (key_bytes + 4) > kMaxSortMemoryIncreaseBytes) {",
    ),
    "transpose-memory-off-by-one": (
        SORT,
        'if (memory_increase_bytes >= kMaxSortMemoryIncreaseBytes) {\n    VLOG(2) << "Transposing',
        'if (memory_increase_bytes > kMaxSortMemoryIncreaseBytes) {\n    VLOG(2) << "Transposing',
    ),
    "table-reads-last-dimension": (
        SORT,
        "const int64_t num_elements =\n      operand_shape.dimensions(sort_op->sort_dimension());",
        "const int64_t num_elements = operand_shape.dimensions().back();",
    ),
    "not-strict-accepted": (
        SORT,
        "(compare->direction() != ComparisonDirection::kLt &&\n         compare->direction() != ComparisonDirection::kGt) ||",
        "compare->direction() == ComparisonDirection::kEq ||",
    ),
    "equality-not-checked": (
        SORT,
        "(!same_operands && !swapped_operands)) {",
        "false) {",
    ),
    "equality-order-not-checked": (
        SORT,
        "if (equality->order() != compare->order() ||\n        (!same",
        "if ((!same",
    ),
    "partial-order-accepted": (
        SORT,
        "compare->order() == ComparisonOrder::kPartial) {",
        "false) {",
    ),
    "dynamic-accepted": (
        SORT,
        "if (operand->shape().is_dynamic()) {\n      return false;",
        "if (false) {\n      return false;",
    ),
    "key-type-not-checked": (
        SORT,
        'VLOG(2) << "CUB can\'t sort one of the keys";\n      return false;',
        'VLOG(2) << "CUB can\'t sort one of the keys";',
    ),
    "rows-unstable": (
        SCATTER,
        "/*is_stable=*/keep_updates_whole);",
        "/*is_stable=*/false);",
    ),
    "rows-always-whole": (
        SCATTER,
        "non_scalar_update && UpdatesAreEqualOrDisjoint(scatter, update_shape);",
        "non_scalar_update;",
    ),
    "rows-never-whole": (
        SCATTER,
        "non_scalar_update && UpdatesAreEqualOrDisjoint(scatter, update_shape);",
        "false;",
    ),
    "rows-part-accepted": (
        SCATTER,
        "if (window_size != (has_index ? 1 : operand_shape.dimensions(dim))) {",
        "if (has_index && window_size != 1) {",
    ),
    "rows-indexed-part-accepted": (
        SCATTER,
        "if (window_size != (has_index ? 1 : operand_shape.dimensions(dim))) {",
        "if (!has_index && window_size != operand_shape.dimensions(dim)) {",
    ),
    "rows-shift-off-by-one": (
        SCATTER,
        "shifted_updates_shape.set_dimensions(0, num_updates - offset);",
        "shifted_updates_shape.set_dimensions(0, num_updates - offset + (offset > 1 ? 1 : 0));",
    ),
    "rows-mask-of-wrong-dimension": (
        SCATTER,
        "indices_mask,\n          {0}));",
        "indices_mask,\n          {1}));",
    ),
}


def main():
    passes, out = map(Path, sys.argv[1:])
    for name, (file, old, new) in DEFECTS.items():
        text = (passes / file).read_text()
        if text.count(old) != 1:
            raise SystemExit(f"{name}: {text.count(old)} places")
        text = text.replace(old, new)
        path = out / name / file
        if not path.exists() or path.read_text() != text:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)


if __name__ == "__main__":
    main()
