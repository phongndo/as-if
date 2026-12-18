import Lean
import AsIf

open Lean

-- Inspect every declaration in imported AsIf modules, including generated ones.
-- Keep this separate from the proof library so metaprogramming stays out of it.
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for file in ← System.FilePath.walkDir "AsIf" do
    unless file.extension == some "lean" do continue
    let name := (file.withExtension "").components.foldl Name.str Name.anonymous
    unless env.header.moduleNames.contains name do
      throwError "proof file outside the AsIf import closure: {file}"
  let mut count := 0
  for name in env.header.moduleNames do
    unless (`AsIf).isPrefixOf name do continue
    let some idx := env.getModuleIdx? name | throwError "missing module {name}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      if let .axiomInfo _ := decl then throwError "local axiom: {decl.name}"
      for ax in ← collectAxioms decl.name do
        unless allowed.contains ax do throwError "{decl.name} depends on {ax}"
      if let .thmInfo _ := decl then count := count + 1
  if count == 0 then throwError "no AsIf theorems were checked"
  IO.println s!"as-if: audited {count} theorems"

#print axioms AsIf.equal_of_sharedEdges
#print axioms AsIf.BF16.biasShift_eq_spec
#print axioms AsIf.BF16.finite
#print axioms AsIf.Grid.optimal
#print axioms AsIf.Grid.round_optimal
#print axioms AsIf.Grid.round_mono
#print axioms AsIf.Format.Binary.bits
#print axioms AsIf.Format.Binary.parity
#print axioms AsIf.Format.Binary.virtual
#print axioms AsIf.Format.Binary.overflow
#print axioms AsIf.Format.Binary.to_zero
#print axioms AsIf.Format.Binary.nearest
#print axioms AsIf.Grid.up_correct
#print axioms AsIf.Fused.inspect_write
#print axioms AsIf.Grid.root_optimal
#print axioms AsIf.RootCompare.binary32
#print axioms AsIf.RootCompare.binary64
#print axioms AsIf.RootCompare.sound
#print axioms AsIf.RootFMA.correct
#print axioms AsIf.RootFMA.binary32
#print axioms AsIf.RootFMA.binary64
#print axioms AsIf.RootFMA.filter_correct
#print axioms AsIf.Preimage.scale_iff
#print axioms AsIf.Preimage.run_iff
#print axioms AsIf.Preimage.search_eq
#print axioms AsIf.Preimage.certificate_iff
#print axioms AsIf.Preimage.rms_correct
#print axioms AsIf.Dyadic.encode_iff
#print axioms AsIf.Dyadic.fast_eq
#print axioms AsIf.RMS.correct
#print axioms AsIf.Ordered.read_eq
#print axioms AsIf.Ordered.roundedLe_iff
#print axioms AsIf.Chain.edge_iff
#print axioms AsIf.Chain.path_sound
#print axioms AsIf.Chain.propose_ok
#print axioms AsIf.Chain.run_correct
#print axioms AsIf.Chain.sound
#print axioms AsIf.Chain.verified
#print axioms AsIf.Odd.round_odd
#print axioms AsIf.Odd.correct
#print axioms AsIf.Odd.half_correct
#print axioms AsIf.Odd.bfloat_correct
#print axioms AsIf.BFOne.isolate
#print axioms AsIf.BFOne.wide_cut
#print axioms AsIf.BFOne.magnitude
#print axioms AsIf.BFOne.wrong_iff
#print axioms AsIf.BFOne.correct
#print axioms AsIf.BFOne.small_iff
#print axioms AsIf.BFOne.bit_eq
#print axioms AsIf.BFOne.bits_eq
#print axioms AsIf.BFOne.lane_correct
#print axioms AsIf.BFOne.transfer
#print axioms AsIf.BFOne.aligned
#print axioms AsIf.BFOne.ir_correct
#print axioms AsIf.BFOne.Packed.far_eq
#print axioms AsIf.BFOne.Packed.selector_eq
#print axioms AsIf.BFOne.Packed.adjust_eq
#print axioms AsIf.BFOne.Packed.fast_eq
#print axioms AsIf.BFOne.Packed.correct
#print axioms AsIf.BFOne.Packed.expand_eq
#print axioms AsIf.BFOne.Packed.gather_eq
#print axioms AsIf.BFOne.Packed.pair_correct
#print axioms AsIf.BFOne.Packed.combined_correct
#print axioms AsIf.BFOne.Packed.block_correct
#print axioms AsIf.BFOne.signed_test
#print axioms AsIf.BFOne.tighter
#print axioms AsIf.BFOne.optimized_correct
#print axioms AsIf.BFOne.mismatch
#print axioms AsIf.BFOne.overflow
#print axioms AsIf.BFOne.boundary
#print axioms AsIf.BFOne.guard
#print axioms AsIf.BFOne.quad_binary
#print axioms AsIf.BFOne.cccl
#print axioms AsIf.HasSize.unique
#print axioms AsIf.HasSize.image
#print axioms AsIf.HasSize.fibers
#print axioms AsIf.BFOne.Census.size
#print axioms AsIf.BFOne.Census.errors
#print axioms AsIf.BFOne.Census.triples
#print axioms AsIf.Division.no_tie
#print axioms AsIf.Division.source
#print axioms AsIf.Division.power_correct
#print axioms AsIf.Division.product_repr
#print axioms AsIf.Division.wide_mul
#print axioms AsIf.Division.wide_correct
#print axioms AsIf.Division.verified
#print axioms AsIf.Division.Residual.gap
#print axioms AsIf.Division.Residual.test_round
#print axioms AsIf.Division.Residual.correct
#print axioms AsIf.Division.Residual.selects_correct
#print axioms AsIf.Division.Residual.make
#print axioms AsIf.Division.Residual.underflow
#print axioms AsIf.Division.Residual.overestimate
#print axioms AsIf.Division.Residual.lower_bits
#print axioms AsIf.Division.Residual.guarded
#print axioms AsIf.Division.Residual.mixed_correct
#print axioms AsIf.Division.Promote.boundary
#print axioms AsIf.Division.Promote.floor_gt
#print axioms AsIf.Division.Promote.correct
#print axioms AsIf.Division.Promote.midpoint32
#print axioms AsIf.Division.Promote.binary32
#print axioms AsIf.Division.Promote.verified
#print axioms AsIf.Division.Promote.floor32_gt
#print axioms AsIf.Division.Promote.half_interval
#print axioms AsIf.Division.Promote.three_tenths
#print axioms AsIf.Division.Difference.difference_one
#print axioms AsIf.Division.Difference.cut
#print axioms AsIf.Division.Difference.correct
#print axioms AsIf.Division.Difference.lower
#print axioms AsIf.Division.Difference.verified
#print axioms AsIf.Division.Difference.promoted
#print axioms AsIf.Division.Difference.binary16
#print axioms AsIf.Division.Difference.bfloat16
#print axioms AsIf.Division.Difference.binary32
#print axioms AsIf.Division.Difference.binary64
#print axioms AsIf.Division.Difference.quarter
#print axioms AsIf.Division.Difference.three_quarters
#print axioms AsIf.Division.Difference.cancellation
#print axioms AsIf.Division.Difference.plus
#print axioms AsIf.NMS.scalar_greedy
#print axioms AsIf.NMS.paint_future
#print axioms AsIf.NMS.correct
#print axioms AsIf.NMS.search_any
#print axioms AsIf.NMS.backwards_correct
#print axioms AsIf.NMS.chain
#print axioms AsIf.NMS.Panel.active_lane
#print axioms AsIf.NMS.Panel.clear
#print axioms AsIf.NMS.Panel.walk_eq
#print axioms AsIf.NMS.Panel.forward_eq
#print axioms AsIf.NMS.Panel.probe_eq
#print axioms AsIf.NMS.Panel.compact_eq
#print axioms AsIf.NMS.Panel.reverse_eq
#print axioms AsIf.NMS.IoU.extent_le
#print axioms AsIf.NMS.IoU.inter_le
#print axioms AsIf.NMS.IoU.sum_bound
#print axioms AsIf.NMS.IoU.bounds
#print axioms AsIf.NMS.IoU.triple_gap
#print axioms AsIf.NMS.IoU.difference_half
#print axioms AsIf.NMS.IoU.half_fused
#print axioms AsIf.NMS.IoU.half32
#print axioms AsIf.NMS.IoU.half64
#print axioms AsIf.NMS.IoU.rounded_three
#print axioms AsIf.NMS.IoU.guarded
#print axioms AsIf.NMS.IoU.plan
#print axioms AsIf.NMS.IoU.fast_eq
#print axioms AsIf.NMS.IoU.verified
#print axioms AsIf.NMS.IoU.twice
#print axioms AsIf.NMS.IoU.compare_eq
#print axioms AsIf.NMS.IoU.scan_correct
#print axioms AsIf.NMS.sorted_identity
#print axioms AsIf.NMS.IoU.sorted_scan
#print axioms AsIf.NMS.IoU.seven_tenths
#print axioms AsIf.NMS.IoU.half_boxes
#print axioms AsIf.NMS.IoU.round_denominator
#print axioms AsIf.NMS.IoU.rational_seven
#print axioms AsIf.Sum.round_add
#print axioms AsIf.Sum.correct
#print axioms AsIf.Sum.fits
#print axioms AsIf.X86.BF16Scalar.correct
#print axioms AsIf.BF16.lift_correct
#print axioms AsIf.X86.BF16Lanes.store_lift
#print axioms AsIf.X86.BF16Lanes.probe_eq
#print axioms AsIf.X86.BF16Row.correct
#print axioms AsIf.X86.BF16Row.result
#print axioms AsIf.X86.Dot.body_lane
#print axioms AsIf.X86.Dot.tree_lane
#print axioms AsIf.X86.Dot.reduced
#print axioms AsIf.X86.Dot.TileImage.correct
#print axioms AsIf.X86.Dot.correct
#print axioms AsIf.X86.Dot.result
#print axioms AsIf.X86.Dot.different
#print axioms AsIf.X86.Dot.short_difference
#print axioms AsIf.X86.Library.reduced
#print axioms AsIf.X86.Library.continue_iff
#print axioms AsIf.X86.Library.correct
#print axioms AsIf.X86.Library.Post.result
#print axioms AsIf.X86.Library.Post.frame
#print axioms AsIf.X86.Library.equivalent
#print axioms AsIf.X86.Dot.Merge.add
#print axioms AsIf.X86.Dot.Merge.correct
#print axioms AsIf.X86.Dot.Merge.need_zero
#print axioms AsIf.X86.Dot.Merge.reachable
#print axioms AsIf.X86.Dot.Narrow.merge_eq
#print axioms AsIf.X86.Dot.Narrow.image
#print axioms AsIf.X86.Dot.Narrow.correct
#print axioms AsIf.X86.Dot.Narrow.result
#print axioms AsIf.X86.Dot.Narrow.equivalent
#print axioms AsIf.X86.Dot.Panel.scheduled
#print axioms AsIf.X86.Dot.Panel.unique
#print axioms AsIf.X86.Dot.Panel.lanes_unique
#print axioms AsIf.X86.Dot.Panel.length
#print axioms AsIf.X86.Dot.Panel.writer
#print axioms AsIf.X86.Dot.Panel.call_args
#print axioms AsIf.X86.Dot.Panel.load_bound
#print axioms AsIf.X86.Dot.Panel.output_bound
#print axioms AsIf.X86.Dot.Panel.stack_same
#print axioms AsIf.X86.Dot.Panel.correct
#print axioms AsIf.X86.Dot.Panel.result
#print axioms AsIf.X86.Dot.Panel.change_image
#print axioms AsIf.X86.Dot.Panel.same_memory
#print axioms AsIf.X86.Dot.Panel.equivalent
#print axioms AsIf.X86.Dot.Panel.direct_args
#print axioms AsIf.X86.Dot.Panel.direct_store
#print axioms AsIf.X86.Dot.Panel.calls_grid
#print axioms AsIf.X86.Dot.Panel.calls_length
#print axioms AsIf.X86.Dot.Panel.Rows.unique
#print axioms AsIf.X86.Dot.Panel.matched
#print axioms AsIf.X86.Dot.Fixed.symbolic
#print axioms AsIf.X86.Dot.Fixed.safe
#print axioms AsIf.X86.Dot.Fixed.twelve
#print axioms AsIf.X86.Dot.Fixed.lane
#print axioms AsIf.X86.Dot.Fixed.upper
#print axioms AsIf.X86.Dot.Fixed.Image.correct
#print axioms AsIf.X86.Dot.Fixed.Image.result
#print axioms AsIf.X86.Dot.Fixed.Image.equivalent
#print axioms AsIf.X86.Dot.Panel.reorder
#print axioms AsIf.X86.Dot.Panel.ideal_post
#print axioms AsIf.X86.Dot.Panel.any_order
#print axioms AsIf.X86.Dot.Fixed.Product.scheduled
#print axioms AsIf.X86.Dot.Fixed.Product.unique
#print axioms AsIf.X86.Dot.Fixed.Product.tile_count
#print axioms AsIf.X86.Dot.Fixed.Product.writer
#print axioms AsIf.X86.Dot.Fixed.Product.calls_grid
#print axioms AsIf.X86.Dot.Fixed.Product.call_args
#print axioms AsIf.X86.Dot.Fixed.Product.load_bound
#print axioms AsIf.X86.Dot.Fixed.Product.store_bound
#print axioms AsIf.X86.Dot.Fixed.Product.correct
#print axioms AsIf.X86.Dot.Fixed.Product.result
#print axioms AsIf.X86.Dot.Fixed.Product.matched
#print axioms AsIf.Quantize257.unique_nearest_on_grid
