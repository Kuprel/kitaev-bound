import Kitaev

/-!
# Check both bounds for the first zero in isolation

Run `lake env lean checks/Audit.lean` after `lake build`.
Check the endpoints using the original ground predicate, then audit every
declaration in the mathematical modules imported by the proof.
-/

set_option autoImplicit false

open Theory Theory.KitaevStrict UnsolvedTargets.Kitaev Filter Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

-- This includes the endpoint even for a sequence supplied independently.
example (E : ℕ → ℝ) (hE : ∀ n, ground (n+3) (4584/10000) (E n)) :
    ∃ e : ℝ, Tendsto (fun n => E n / ((n+3 : ℕ) : ℝ)) atTop (𝓝 e) ∧ 0 < e := by
  exact KitaevSpin.positive ⟨by norm_num, by norm_num⟩ hE

#print axioms Theory.KitaevCheck.gram_lower_of_error
#print axioms Theory.KitaevSpin.of_tests
#print axioms Theory.KitaevSpin.DensityBound.join
#print axioms Theory.KitaevLimit.ground_limit
#print axioms Theory.KitaevLimit.least_zero
#print axioms Theory.KitaevSpin.DensityBound.least
#print axioms Theory.KitaevSpin.pauli_estimates
#print axioms Theory.KitaevSpin.pauli_path
#print axioms Theory.KitaevSpin.DensityBound.pauli_limit
#print axioms Theory.KitaevReduced.interval_positive
#print axioms Theory.KitaevPauli.density_margin
#print axioms Theory.KitaevPauli.periodic_eq
#print axioms Theory.KitaevPauli.spin_error
#print axioms Theory.KitaevPauli.spinGround_iff
#print axioms Theory.KitaevPauli.spinSum_eq
#print axioms Theory.KitaevPauli.spinH_pauli
#print axioms Theory.KitaevPauli.restored_iff
#print axioms Theory.KitaevSpin.first_zero_pauli
#print axioms Theory.KitaevSpin.first_zero_spin
#print axioms Theory.KitaevSpin.four
#print axioms Theory.KitaevSpin.positive
#print axioms Theory.KitaevSpin.first_zero_strict
#print axioms Theory.KitaevSpin.first_zero_target
#print axioms Theory.KitaevSpin.critical_strict

#print axioms Theory.Kitaev457.positive
#print axioms Theory.Kitaev457.first_zero_gt_457
#print axioms Theory.Kitaev457.first_zero_ring
#print axioms Theory.Kitaev457.critical_window

#print axioms Theory.KitaevStrict.JW.Taper.moved_square
#print axioms Theory.KitaevStrict.JW.moved_tail
#print axioms Theory.KitaevStrict.JW.quick_rate
#print axioms Theory.KitaevStrict.JW.quick_error
#print axioms Theory.KitaevStrict.Band.rate_integral
#print axioms Theory.KitaevStrict.Pair.pin_gap
#print axioms Theory.KitaevStrict.least_zero_lt_4999
#print axioms Theory.KitaevStrict.zero_from_4999
#check Theory.KitaevStrict.least_zero_lt_4999
#check Theory.KitaevStrict.zero_from_4999
#print axioms Theory.KitaevStrict.path_numeric
#print axioms Theory.KitaevStrict.least_zero_le
#print axioms Theory.KitaevStrict.ring_rate
#print axioms Theory.KitaevStrict.restoration
#print axioms Theory.KitaevStrict.zero_interval
#print axioms Theory.KitaevStrict.upper_exact
#print axioms Theory.KitaevStrict.path_exact
#print axioms Theory.KitaevStrict.path_lt_upper
#print axioms Theory.KitaevStrict.path_rate
#print axioms Theory.KitaevStrict.path_zero
#print axioms Theory.KitaevStrict.path_restoration
#print axioms Theory.KitaevStrict.zero_before_upper
#print axioms Theory.KitaevStrict.JW.gap_above
#print axioms Theory.KitaevStrict.GroundDoublet.dimension
#print axioms Theory.KitaevStrict.GroundDoublet.eigenvalue_gap
#print axioms Theory.KitaevStrict.JW.exact_doublet
#print axioms Theory.KitaevStrict.doublet_gap
#print axioms Theory.KitaevStrict.restored_and_gapped
#print axioms Theory.KitaevPauli.restored_and_gapped
#check Theory.KitaevPauli.restored_and_gapped
#print axioms Theory.KitaevPauli.Ring.no_kernel
#print axioms Theory.KitaevPauli.finite_doublet
#check Theory.KitaevPauli.finite_doublet
#print axioms Theory.KitaevPauli.endpoint_doublet
#print axioms Theory.KitaevPauli.doublet_all
#print axioms Theory.KitaevPauli.remove_cutoff
#print axioms Theory.KitaevPauli.all_sizes_gap
#print axioms Theory.KitaevPauli.Response.variational
#print axioms Theory.KitaevPauli.Response.monotone_of_dense
#print axioms Theory.KitaevPauli.Response.interval_iff
#check Theory.KitaevPauli.all_sizes_gap
#check Theory.KitaevPauli.Response.interval_iff
#print axioms Theory.KitaevStrict.GroundDoublet.of_eigenvalues
#print axioms Theory.KitaevPauli.Ring.rotation_ground
#print axioms Theory.Goldstone.orthogonal
#print axioms Theory.Goldstone.gap_bound
#print axioms Theory.KitaevPauli.periodic_gap_bound
#print axioms Theory.KitaevPauli.excitation_below
#print axioms Theory.KitaevPauli.scaled_gapless
#print axioms Theory.KitaevPauli.gapless
#print axioms Theory.KitaevPauli.restored_of_gap
#print axioms Theory.KitaevPauli.restored_of_scaled_gap
#check Theory.KitaevPauli.periodic_gap_bound
#check Theory.KitaevPauli.excitation_below
#check Theory.KitaevPauli.gapless
#check Theory.KitaevPauli.restored_of_gap
#check Theory.KitaevPauli.restored_of_scaled_gap
#print axioms Theory.KitaevStrict.first_zero_strict
#print axioms Theory.KitaevStrict.first_zero_target
#print axioms Theory.KitaevStrict.critical_strict

-- This statement only uses the catalogue's ground predicate and explicit constants.
example : ∃ a : ℝ, 0.4584 < a ∧ a < 1/2-1/10^4 ∧
    ∀ α : ℝ, α ∈ Icc 0 (1/2 : ℝ) →
      ∃ E : ℕ → ℝ, ∃ e : ℝ, (∀ n, ground (n+3) α (E n)) ∧
        Tendsto (fun n => E n / ((n+3:ℕ):ℝ)) atTop (𝓝 e) ∧
        (α < a → 0 < e) ∧ (α = a ∨ 1/2-1/10^4 ≤ α → e = 0) := by
  exact KitaevSpin.first_zero_target

example (α : ℝ) (ha : α ∈ Icc (1/2-1/10^4) (1/2:ℝ)) (E : ℕ → ℝ)
    (g : ∀ n, ground (n+3) α (E n)) :
    Tendsto (fun n => E n / ((n+3:ℕ):ℝ)) atTop (𝓝 0) := by
  rw [← upper_exact] at ha
  exact restoration ha g

#print axioms Theory.KitaevStrict.JW.reference
#print axioms Theory.KitaevStrict.JW.reference_long
#print axioms Theory.KitaevStrict.JW.physical_light
#print axioms Theory.KitaevStrict.JW.Taper.test_nonneg
#print axioms Theory.KitaevStrict.JW.Taper.local_total
#print axioms Theory.KitaevStrict.JW.increment_sum
#print axioms Theory.KitaevStrict.JW.upgraded
#print axioms Theory.KitaevStrict.Pair.directed_gap
#print axioms Theory.KitaevStrict.System.relative
#print axioms Theory.KitaevStrict.System.pointwise
#print axioms Theory.KitaevStrict.JW.site_cancellation
#print axioms Theory.KitaevStrict.JW.history

-- Strictness requires an actual zero below the nominal left endpoint.
example : ∃ x : ℝ, 0 ≤ x ∧ x < 1/2-1/10^4 ∧
    ∀ E : ℕ → ℝ, (∀ n, ground (n+3) x (E n)) →
      Tendsto (fun n => E n / ((n+3:ℕ):ℝ)) atTop (𝓝 0) := by
  exact ⟨pathLeft,path_pos.le,path_lt_upper,
    fun _ g => path_restoration ⟨le_rfl,path_lt_half.le⟩ g⟩

#check KitaevSpin.first_zero_strict
#check ring_rate
#check zero_before_upper
#check restoration

-- Explicit finite-size threshold, normalization and upper endpoint of the paper.
example {N : ℕ} [NeZero N] (hn : 2^30 ≤ N) {α E : ℝ}
    (ha : α ∈ Icc (1/2-1/10^4) (1/2:ℝ)) (g : ground N α E) :
    0 ≤ E ∧ (N:ℝ)^2 * E ≤ (1/2:ℝ)^49 := by
  rw [← upper_exact] at ha
  exact ring_rate (by norm_num at hn; exact hn) ha g

example {N : ℕ} [NeZero N] (hn : 512 < N) :
    (1/60:ℝ) • (1-JW.P N) ≤ JW.H N 0 := JW.reference hn

example {N : ℕ} [NeZero N] (hn : 2^30 ≤ N) :
    (119/1000:ℝ) • (1-JW.P N) ≤ JW.H N 0 := JW.reference_long hn

-- Test both closed endpoints in decimal notation, and the extended left endpoint.
example : KitaevLimit.densityE 0.4999 = 0 :=
  zero_from_4999 ⟨le_rfl, by norm_num⟩

example : KitaevLimit.densityE (1/2) = 0 :=
  zero_from_4999 ⟨by norm_num, le_rfl⟩

example : KitaevLimit.densityE (1/2-1/9999) = 0 :=
  path_zero (by rw [path_numeric]; constructor <;> norm_num)

#print axioms Theory.KitaevStrict.JW.Stages.HardCore.Chain.identity
#check Theory.KitaevStrict.JW.Stages.HardCore.Chain.identity
#print axioms Theory.KitaevStrict.JW.Stages.HardCore.extract
#check Theory.KitaevStrict.JW.Stages.HardCore.extract
#print axioms Theory.KitaevStrict.JW.Stages.HardCore.profile_bound
#check Theory.KitaevStrict.JW.Stages.HardCore.profile_bound
#print axioms Theory.KitaevStrict.JW.Stages.group_norm
#check Theory.KitaevStrict.JW.Stages.group_norm
#print axioms Theory.KitaevStrict.JW.Stages.Half.inner_light
#check Theory.KitaevStrict.JW.Stages.Half.inner_light
#print axioms Theory.KitaevStrict.JW.Stages.Fine.localize
#check Theory.KitaevStrict.JW.Stages.Fine.localize
#print axioms Theory.KitaevStrict.JW.Stages.Pulse.integral_ceiling
#check Theory.KitaevStrict.JW.Stages.Pulse.integral_ceiling
#print axioms Theory.KitaevStrict.JW.Stages.Rebate.income_le
#check Theory.KitaevStrict.JW.Stages.Rebate.income_le
#print axioms Theory.KitaevStrict.JW.Stages.Window.short_offset
#check Theory.KitaevStrict.JW.Stages.Window.short_offset
#print axioms Theory.KitaevStrict.JW.Stages.Window.long_price
#check Theory.KitaevStrict.JW.Stages.Window.long_price
#print axioms Theory.KitaevStrict.JW.Stages.Window.short_price
#check Theory.KitaevStrict.JW.Stages.Window.short_price
#print axioms Theory.KitaevStrict.JW.Stages.Half.start_bound
#check Theory.KitaevStrict.JW.Stages.Half.start_bound
#print axioms Theory.KitaevStrict.JW.Stages.Half.rate_log
#check Theory.KitaevStrict.JW.Stages.Half.rate_log
#print axioms Theory.KitaevStrict.JW.Stages.Half.paired
#check Theory.KitaevStrict.JW.Stages.Half.paired
#print axioms Theory.KitaevStrict.JW.Stages.Pulse.amp_sharp
#check Theory.KitaevStrict.JW.Stages.Pulse.amp_sharp
#print axioms Theory.KitaevStrict.JW.Stages.Pulse.sharp_decay
#check Theory.KitaevStrict.JW.Stages.Pulse.sharp_decay
#print axioms Theory.KitaevStrict.JW.Stages.sharp_window
#check Theory.KitaevStrict.JW.Stages.sharp_window
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.count_bound
#check Theory.KitaevStrict.JW.Stages.Rotor.count_bound
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.counts
#check Theory.KitaevStrict.JW.Stages.Rotor.counts
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.third_density
#check Theory.KitaevStrict.JW.Stages.Rotor.third_density
#print axioms Theory.KitaevStrict.JW.Stages.centered_norm
#check Theory.KitaevStrict.JW.Stages.centered_norm
#print axioms Theory.KitaevStrict.JW.Stages.centered_motion
#check Theory.KitaevStrict.JW.Stages.centered_motion
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveBase
#check Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveBase
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveShifted
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.Formula.normBase
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.Formula.normShifted
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveLoFeed
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveHiFeed
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.Formula.angle_positive
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.Formula.square_angle_eq
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.Feed.packet_sum
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.Feed.packet_norm
#print axioms Theory.KitaevStrict.JW.Stages.carrier_eq
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.piece_sum
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.gauged_sub
#check Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveShifted
#check Theory.KitaevStrict.JW.Stages.Rotor.Formula.normBase
#check Theory.KitaevStrict.JW.Stages.Rotor.Formula.normShifted
#check Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveLoFeed
#check Theory.KitaevStrict.JW.Stages.Rotor.Formula.positiveHiFeed
#check Theory.KitaevStrict.JW.Stages.Rotor.Formula.angle_positive
#check Theory.KitaevStrict.JW.Stages.Rotor.Formula.square_angle_eq
#check Theory.KitaevStrict.JW.Stages.Rotor.Feed.packet_sum
#check Theory.KitaevStrict.JW.Stages.Rotor.Feed.packet_norm
#check Theory.KitaevStrict.JW.Stages.carrier_eq
#check Theory.KitaevStrict.JW.Stages.Rotor.piece_sum
#check Theory.KitaevStrict.JW.Stages.Rotor.gauged_sub
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.ends_ok
#check Theory.KitaevStrict.JW.Stages.Rotor.ends_ok
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.patch_sum
#check Theory.KitaevStrict.JW.Stages.Rotor.patch_sum
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.patch_below
#check Theory.KitaevStrict.JW.Stages.Rotor.patch_below
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.patch_even
#check Theory.KitaevStrict.JW.Stages.Rotor.patch_even
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.square_guarded
#check Theory.KitaevStrict.JW.Stages.Rotor.square_guarded
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.gauged_F
#check Theory.KitaevStrict.JW.Stages.Rotor.gauged_F
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.long_error
#check Theory.KitaevStrict.JW.Stages.Rotor.long_error
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.rapid_error
#check Theory.KitaevStrict.JW.Stages.Rotor.rapid_error
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.rapid_rate
#check Theory.KitaevStrict.JW.Stages.Rotor.rapid_rate
#print axioms Theory.KitaevStrict.JW.Stages.Rotor.long_rate
#check Theory.KitaevStrict.JW.Stages.Rotor.long_rate
#print axioms Theory.KitaevStrict.JW.Stages.drift_deriv
#check Theory.KitaevStrict.JW.Stages.drift_deriv
#print axioms Theory.KitaevStrict.JW.Stages.change_sum
#check Theory.KitaevStrict.JW.Stages.change_sum
#print axioms Theory.KitaevStrict.JW.Stages.preserve
#check Theory.KitaevStrict.JW.Stages.preserve
#print axioms Theory.KitaevStrict.JW.Stages.Cert.charge_exact
#check Theory.KitaevStrict.JW.Stages.Cert.charge_exact
#print axioms Theory.KitaevStrict.JW.Stages.Midpoint.test_eq
#check Theory.KitaevStrict.JW.Stages.Midpoint.test_eq
#print axioms Theory.KitaevStrict.JW.Stages.Midpoint.budget
#check Theory.KitaevStrict.JW.Stages.Midpoint.budget
#print axioms Theory.KitaevStrict.JW.Stages.Midpoint.total
#check Theory.KitaevStrict.JW.Stages.Midpoint.total
#print axioms Theory.KitaevStrict.JW.Stages.exposure_next
#check Theory.KitaevStrict.JW.Stages.exposure_next
#print axioms Theory.KitaevStrict.JW.Stages.Burst.remainder_le
#check Theory.KitaevStrict.JW.Stages.Burst.remainder_le
#print axioms Theory.KitaevStrict.JW.Stages.Burst.slope_chord
#check Theory.KitaevStrict.JW.Stages.Burst.slope_chord
#print axioms Theory.KitaevStrict.JW.Stages.Burst.integral_lowPoly
#check Theory.KitaevStrict.JW.Stages.Burst.integral_lowPoly
#print axioms Theory.KitaevStrict.JW.Stages.Burst.integral_highPoly
#check Theory.KitaevStrict.JW.Stages.Burst.integral_highPoly
#print axioms Theory.KitaevStrict.JW.Stages.Pulse.edge_cell
#check Theory.KitaevStrict.JW.Stages.Pulse.edge_cell
#print axioms Theory.KitaevStrict.JW.Stages.Faster.integral_area
#check Theory.KitaevStrict.JW.Stages.Faster.integral_area
#print axioms Theory.KitaevStrict.JW.Stages.Cert.radius_reserve
#check Theory.KitaevStrict.JW.Stages.Cert.radius_reserve
#print axioms Theory.KitaevStrict.JW.Stages.Half.block_light
#check Theory.KitaevStrict.JW.Stages.Half.block_light
#print axioms Theory.KitaevStrict.JW.Stages.Focus.source_local
#check Theory.KitaevStrict.JW.Stages.Focus.source_local
#print axioms Theory.KitaevStrict.JW.Stages.refine_block
#check Theory.KitaevStrict.JW.Stages.refine_block
#print axioms Theory.KitaevStrict.JW.Stages.three_blocks
#check Theory.KitaevStrict.JW.Stages.three_blocks
#print axioms Theory.KitaevStrict.JW.Stages.Vacuum.both
#check Theory.KitaevStrict.JW.Stages.Vacuum.both
#print axioms Theory.KitaevStrict.JW.Stages.split_bound
#check Theory.KitaevStrict.JW.Stages.split_bound
#print axioms Theory.KitaevStrict.JW.Stages.Cert.accepts_step
#check Theory.KitaevStrict.JW.Stages.Cert.accepts_step
#print axioms Theory.KitaevStrict.JW.Stages.Step.covers
#check Theory.KitaevStrict.JW.Stages.Step.covers
#print axioms Theory.KitaevStrict.JW.Stages.Cert.check_covers
#check Theory.KitaevStrict.JW.Stages.Cert.check_covers
#print axioms Theory.KitaevStrict.JW.Stages.span_of_cover
#check Theory.KitaevStrict.JW.Stages.span_of_cover
#print axioms Theory.KitaevStrict.JW.Stages.Cert.covers_stop499247
#print axioms Theory.KitaevStrict.JW.Stages.Cert.covers_stop4992
#check Theory.KitaevStrict.JW.Stages.Cert.covers_stop499247
#check Theory.KitaevStrict.JW.Stages.Cert.covers_stop4992
#print axioms Theory.KitaevStrict.span_4998
#check Theory.KitaevStrict.span_4998
#print axioms Theory.KitaevStrict.span_4997
#check Theory.KitaevStrict.span_4997
#print axioms Theory.KitaevStrict.span_4996
#check Theory.KitaevStrict.span_4996
#print axioms Theory.KitaevStrict.span_4995
#check Theory.KitaevStrict.span_4995
#print axioms Theory.KitaevStrict.span_4994
#check Theory.KitaevStrict.span_4994
#print axioms Theory.KitaevStrict.span_4993
#check Theory.KitaevStrict.span_4993
#print axioms Theory.KitaevStrict.span_49925
#check Theory.KitaevStrict.span_49925
#print axioms Theory.KitaevStrict.span_499247
#print axioms Theory.KitaevStrict.span_4992
#check Theory.KitaevStrict.span_499247
#check Theory.KitaevStrict.span_4992
#print axioms Theory.KitaevStrict.least_zero_le_staged
#check Theory.KitaevStrict.least_zero_le_staged
#print axioms Theory.KitaevStrict.least_zero_lt_499247
#print axioms Theory.KitaevStrict.least_zero_lt_4992
#print axioms Theory.KitaevStrict.staged_width_4992
#print axioms Theory.KitaevStrict.least_zero_le_staged_4992
#check Theory.KitaevStrict.least_zero_lt_499247
#check Theory.KitaevStrict.least_zero_lt_4992
#check Theory.KitaevStrict.staged_width_4992
#check Theory.KitaevStrict.least_zero_le_staged_4992
#print axioms Theory.KitaevStrict.least_zero_lt_49925
#check Theory.KitaevStrict.least_zero_lt_49925
#print axioms Theory.KitaevStrict.zero_from_499247
#print axioms Theory.KitaevStrict.zero_from_4992
#check Theory.KitaevStrict.zero_from_499247
#check Theory.KitaevStrict.zero_from_4992
#print axioms Theory.KitaevStrict.zero_from_49925
#check Theory.KitaevStrict.zero_from_49925
#print axioms Theory.KitaevStrict.staged_width
#check Theory.KitaevStrict.staged_width
#print axioms Theory.KitaevPauli.restored_and_gapped_49925
#check Theory.KitaevPauli.restored_and_gapped_49925
#print axioms Theory.KitaevPauli.restored_and_gapped_499247
#print axioms Theory.KitaevPauli.restored_and_gapped_4992
#check Theory.KitaevPauli.restored_and_gapped_499247
#check Theory.KitaevPauli.restored_and_gapped_4992
#print axioms Theory.KitaevPauli.all_sizes_gap_499247
#print axioms Theory.KitaevPauli.all_sizes_gap_4992
#check Theory.KitaevPauli.all_sizes_gap_499247
#check Theory.KitaevPauli.all_sizes_gap_4992
#print axioms Theory.KitaevSpin.DensityBound.staged
#check Theory.KitaevSpin.DensityBound.staged
#print axioms Theory.KitaevSpin.first_zero_staged
#check Theory.KitaevSpin.first_zero_staged

#print axioms Theory.KitaevStrict.JW.Stages.Midpoint.density_bound
#print axioms Theory.KitaevSpin.DensityBound.staged_4992
#print axioms Theory.KitaevSpin.first_zero_staged_4992
#check Theory.KitaevSpin.first_zero_staged_4992

example : KitaevLimit.densityE (2500000/5008013) = 0 :=
  span_4992.zero ⟨le_rfl, by norm_num⟩

example : KitaevLimit.densityE 0.4992 = 0 :=
  zero_from_4992 ⟨le_rfl, by norm_num⟩

-- Exercise the endpoints in the original normalization.
example : KitaevLimit.densityE (10000000/20030167) = 0 :=
  span_499247.zero ⟨le_rfl, by norm_num⟩

example : KitaevLimit.densityE 0.499247 = 0 :=
  zero_from_499247 ⟨le_rfl, by norm_num⟩

example : KitaevLimit.densityE 0.49925 = 0 :=
  zero_from_49925 ⟨le_rfl, by norm_num⟩

example : KitaevLimit.densityE (1/2 - 3/3997) = 0 :=
  zero_from_499247 ⟨by norm_num, by norm_num⟩

example : KitaevLimit.densityE (1/2) = 0 :=
  zero_from_499247 ⟨by norm_num, le_rfl⟩

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut modules : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if #[`math, `physics, `problems, `checks].any (fun m => m.isPrefixOf mod.module) then
      throwError "Unexpected import {mod.module}"
    unless (`Kitaev).isPrefixOf mod.module do continue
    modules := modules.insert mod.module
    count := count + 1
    for name in data.constNames, decl in data.constants do
      if decl.isAxiom then throwError "New axiom {name}"
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      decls := decls + 1
  for path in ← _root_.System.FilePath.walkDir "Kitaev" do
    if path.extension != some "lean" then continue
    unless modules.contains (← moduleNameOfFileName path none) do
      throwError "Missing import for {path}"
  if decls == 0 then throwError "Missing Kitaev proofs"
  logInfo m!"Audited {decls} declarations in {count} Kitaev modules"
