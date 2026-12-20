import Kitaev.Upper.Local

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Anchoring a defect at one cell -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

theorem Shift.S_reverse (T : Shift N A) (x : A) :
    T.S x = ∑ j ∈ Finset.range N, T.t (-(j:ℤ)) x := by
  rw [← T.S_t (1-N), Shift.S, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [T.add, show (↑(N-1-j) : ℤ)+(1-N) = -(j:ℤ) by omega]

theorem shifted_sum (T : Shift N A) (x : A) (j : ℕ) :
    let w := ∑ k ∈ Finset.range j, T.t (-((k:ℤ)+1)) x
    w - T.t 1 w = T.t (-(j:ℤ)) x - x := by
  dsimp only
  rw [map_sum, ← Finset.sum_sub_distrib]
  convert Finset.sum_range_sub (fun k : ℕ => T.t (-(k:ℤ)) x) j using 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [T.add, Nat.cast_add, Nat.cast_one, show (1:ℤ)+-(k+1) = -k by omega]
  · simp

namespace Cells
variable (C : Cells T)

def mark (a : ℤ) (j : ℕ) := C.V a j * (1-C.e (a+j))
def flag (a : ℤ) (n : ℕ) := C.V (a-n) n * (1-C.e a)

theorem markP (a : ℤ) (j : ℕ) : IsStarProjection (C.mark a j) :=
  (C.vP ..).mul (C.proj _).one_sub (negR (C.comV ..))

theorem flagP (a : ℤ) (n : ℕ) : IsStarProjection (C.flag a n) :=
  (C.vP ..).mul (C.proj _).one_sub (negR (C.comV ..))

theorem mark_sum (a : ℤ) (n : ℕ) : ∑ j ∈ Finset.range n, C.mark a j = 1-C.V a n := by
  convert Finset.sum_range_sub' (C.V a) n using 1
  · exact Finset.sum_congr rfl fun j _ => by rw [mark, mul_sub, mul_one, VS]
  · rw [V0]

theorem flag_norm (a : ℤ) (n : ℕ) (x : A) :
    ‖C.flag a n * x‖ ≤ ‖(1-C.e a) * x‖ := by
  rw [flag, mul_assoc]
  exact pn_mul (C.vP ..) _

variable [NeZero N] [PartialOrder A] [StarOrderedRing A]

theorem a_vac (i : ℤ) : C.e i * C.vac = C.vac :=
  (C.comV 0 N i).eq.symm.trans (C.absorb_mod inside_full)

theorem v_vac (a : ℤ) (n : ℕ) : C.V a n * C.vac = C.vac :=
  pmR C.vP_all (C.vP ..) (C.vac_le a n)

theorem vac_mark (a : ℤ) (n : ℕ) : C.vac * C.mark a n = 0 := by
  have t : C.vac * C.V a n = C.vac := pmL C.vP_all (C.vP ..) (C.vac_le a n)
  rw [mark, ← mul_assoc, t, mul_sub, mul_one, show C.vac*C.e (a+n) = C.vac from
    C.absorb_mod inside_full, sub_self]

theorem a_vanish (a : ℤ) {x : A} (h : Commute (C.e a) x) :
    (1-C.e a)*x*C.vac = 0 := by
  rw [(negL h).eq, mul_assoc, sub_mul, one_mul, C.a_vac, sub_self, mul_zero]

theorem cell_shift_com {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (j d : ℤ) (h : ¬ inside N (d+a) n j) :
    Commute (C.e j) (T.t d x) := by
  simpa only [C.shift,add_sub_cancel] using (loc _ (mt (inside_shift d).mpr h)).map (T.t d)

theorem cell_hit {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (g : 2*n ≤ N) (j : ℕ) (h : j < n) :
    C.flag a n * T.t (-j : ℤ) x * C.vac = T.t (-j : ℤ) (C.mark a j * x) * C.vac := by
  let b := a - (n:ℤ)
  let v := C.V b (n-j)
  have l : Commute v (T.t (-(j:ℤ)) x) := by
    apply C.Vcom
    intro i hi hk
    exact C.cell_shift_com loc _ _ (out_before (by omega) (by omega))
  have k : Commute v (T.t (-(j:ℤ)) (C.mark a j)) := by
    rw [mark, map_mul, C.shiftV, map_sub, map_one, C.shift]
    exact (C.comVV ..).mul_right (negR (C.comV ..))
  have r : C.flag a n = v * T.t (-(j:ℤ)) (C.mark a j) := by
    rw [mark, map_mul, C.shiftV, map_sub, map_one, C.shift,
      show (-(j:ℤ))+(a+j) = a by omega, ← mul_assoc,
      show -(j:ℤ)+a = b+(↑(n-j):ℤ) by unfold b; omega]
    unfold v
    rw [← C.Vadd,Nat.sub_add_cancel (by omega : j ≤ n)]
    rfl
  rw [r, k.eq, mul_assoc _ v, l.eq, mul_assoc, mul_assoc _ v, show v*C.vac=C.vac from C.v_vac _ _, map_mul, mul_assoc]

theorem all_hits {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (g : 2*n ≤ N) :
    C.flag a n * T.S x * C.vac =
      ∑ j ∈ Finset.range n, T.t (-j : ℤ) (C.mark a j * x) * C.vac := by
  rw [Shift.S_reverse, Finset.mul_sum, Finset.sum_mul]
  have b : Finset.range n ⊆ Finset.range N := Finset.range_mono (by omega)
  refine (Finset.sum_subset b ?_).symm.trans (Finset.sum_congr rfl ?_)
  · intro j hj hn
    simp only [Finset.mem_range] at hj hn
    have h := C.cell_shift_com loc a (-j : ℤ) (out_after (by omega) (by omega))
    rw [flag, mul_assoc, mul_assoc, ← mul_assoc (1-C.e a), C.a_vanish a h, mul_zero]
  · exact fun j hj => C.cell_hit loc g _ (Finset.mem_range.mp hj)

def mover (a : ℤ) (n : ℕ) (x : A) :=
  ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range j, T.t (-((k:ℤ)+1)) (C.mark a j * x)

theorem regroup (a : ℤ) (n : ℕ) (x : A) :
    C.mover a n x = ∑ k ∈ Finset.range n,
      T.t (-((k:ℤ)+1)) ((C.V a (k+1) - C.V a n)*x) := by
  induction n with
  | zero => simp [mover]
  | succ n ih =>
    rw [mover, Finset.sum_range_succ, ← mover, ih, Finset.sum_range_succ _ n,
      sub_self, zero_mul, map_zero, add_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← map_add, ← add_mul, mark, mul_sub, mul_one, ← C.VS]
    congr 2
    abel

theorem mover_bound (a : ℤ) (n : ℕ) (x : A) :
    ‖C.mover a n x‖ ≤ (n:ℝ)*‖x‖ := by
  rw [C.regroup]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _k ∈ Finset.range n, ‖x‖ := by
      apply Finset.sum_le_sum
      intro k hk
      have e := Finset.mem_range.mp hk
      rw [Shift.norm_t]
      exact pn_mul (flip_sup (C.vP ..) (C.vP ..) (C.v_le le_rfl (by omega))) _
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem mover_zero (a : ℤ) (n : ℕ) (x : A) : C.vac * C.mover a n x = 0 := by
  rw [mover, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [← C.svac (-((k:ℤ)+1)), ← map_mul, ← mul_assoc, C.vac_mark, zero_mul, map_zero]

theorem move_eq {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (g : 2*n ≤ N) :
    (x+(C.mover a n x-T.t 1 (C.mover a n x))) * C.vac =
      C.V a n * x * C.vac + C.flag a n * T.S x * C.vac := by
  rw [C.all_hits loc g, mover, map_sum, ← Finset.sum_sub_distrib]
  simp only [shifted_sum]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, C.mark_sum, sub_mul, one_mul,
    add_mul, sub_mul, Finset.sum_mul, sub_mul]
  abel

end Cells

namespace Frame

variable [NeZero N] [PartialOrder A] [StarOrderedRing A] {u : ℤ → A} {C : Cells T}

theorem vac_id (F : Frame C u) (x : A) :
    C.vac*T.S x*C.vac = (N:ℝ) • (C.vac*x*C.vac) := by
  obtain ⟨z,hz⟩ := F.single x
  rw [Shift.S, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ _i ∈ Finset.range N, C.vac*x*C.vac := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = T.t j (C.vac*x*C.vac) := by rw [map_mul,map_mul,Cells.svac]
        _ = _ := by rw [hz, map_smul, Cells.svac]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

theorem local_to_global (_F : Frame C u) {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x) :
    C.V a n * x * C.vac = C.vac*x*C.vac := by
  suffices C.vac * (C.V a n * x * C.vac) = C.V a n * x * C.vac by
    rw [← this, ← mul_assoc, ← mul_assoc, pmL C.vP_all (C.vP ..) (C.vac_le ..)]
  have e (i : ℤ) : C.e i * (C.V a n * x * C.vac) = C.V a n * x * C.vac := by
    rw [← mul_assoc, ← mul_assoc]
    by_cases h : inside N a n i
    · rw [(C.comV ..).eq.symm, C.absorb_mod h]
    rw [(C.comV ..).eq.symm, mul_assoc _ (C.e i) x, (loc i h).eq, mul_assoc, mul_assoc, C.a_vac, mul_assoc]
  have b (m : ℕ) : C.V 0 m * (C.V a n * x * C.vac) = C.V a n * x * C.vac := by
    induction m with
    | zero => rw [Cells.V0, one_mul]
    | succ m ih => rw [Cells.VS,mul_assoc,e,ih]
  exact b N

end Frame

namespace Cells

variable [NeZero N] [PartialOrder A] [StarOrderedRing A] (C : Cells T)

/-- This seminorm does not pay for the volume of the whole ring. -/
def detect (i : ℤ) (x : A) := (1-C.e i)*T.S x*C.vac

theorem detect_add (i : ℤ) (x y : A) :
    C.detect i (x+y) = C.detect i x + C.detect i y := by
  simp only [detect, Shift.S_add, mul_add, add_mul]

theorem detect_at (i j : ℤ) (x : A) : ‖C.detect i x‖ = ‖C.detect j x‖ := by
  rw [← T.norm_t (j-i) (C.detect i x),detect,detect,map_mul,map_mul,map_sub,map_one,
    T.t_S,C.shift,sub_add_cancel,Cells.svac]

theorem detect_global (i : ℤ) (x : A) : ‖C.detect i x‖ ≤ (N:ℝ)*‖x‖ :=
  (mul_pn _ C.vP_all).trans ((pn_mul (C.proj i).one_sub _).trans (T.S_norm x))

theorem detect_local {a : ℤ} {n : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (b : ℤ) : ‖C.detect b x‖ ≤ (n:ℝ)*‖x‖ := by
  rcases le_total N n with g|g
  · exact (C.detect_global b x).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast g) (norm_nonneg _))
  rw [C.detect_at b a, detect, Shift.S_reverse, Finset.mul_sum, Finset.sum_mul]
  have sub : Finset.range n ⊆ Finset.range N := Finset.range_mono g
  rw [← Finset.sum_subset sub]
  · apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j ∈ Finset.range n, ‖x‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact (mul_pn _ C.vP_all).trans ((pn_mul (C.proj _).one_sub _).trans_eq (T.norm_t ..))
      _ = _ := by simp
  · intro j hj hn
    simp only [Finset.mem_range] at hj hn
    exact C.a_vanish _ (C.cell_shift_com loc a (-j : ℤ) (out_after (by omega) (by omega)))

end Cells

namespace Frame

variable [NeZero N] [PartialOrder A] [StarOrderedRing A] {u : ℤ → A} {C : Cells T}

theorem anchor_bound (F : Frame C u) {a : ℤ} {n : ℕ} {x y : A}
    (loc : ∀ i, ¬ inside N a n i → Commute (C.e i) x)
    (g : 2*n ≤ N) (k : T.S y * C.vac = 0) :
    ‖(x+(C.mover a n x-T.t 1 (C.mover a n x))) * C.vac‖ ≤
      ‖x-y‖ + ‖C.detect 0 (x-y)‖ := by
  rw [C.move_eq loc g, F.local_to_global loc]
  apply (norm_add_le ..).trans
  apply add_le_add
  · have e : C.vac * y * C.vac = 0 := by
      have f := F.vac_id y
      rw [mul_assoc,k,mul_zero] at f
      exact (smul_eq_zero.mp f.symm).resolve_left (by exact_mod_cast (NeZero.ne N))
    have he : C.vac*x*C.vac = C.vac*(x-y)*C.vac := by
      rw [mul_sub,sub_mul,e,sub_zero]
    rw [he]
    exact (mul_pn _ C.vP_all).trans (pn_mul C.vP_all _)
  · rw [C.detect_at 0 a,Cells.detect, T.S_sub, mul_assoc, mul_assoc, sub_mul (T.S x),k,sub_zero]
    exact C.flag_norm a n _

end Frame

end
end Theory.KitaevStrict
