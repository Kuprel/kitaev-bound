import Kitaev.Upper.PinBits
import Kitaev.Upper.PinData

/-!
# Lifting the 7-bond test to an interval of any length
-/

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open Finset

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

namespace Pin

theorem split_sum (d : ℕ) (f : ℕ → A) :
    ∑ i ∈ range (2*d), f i = ∑ i ∈ range d, (f (2*i) + f (2*i+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    abel

theorem mod_even (i : ℕ) : (2*i)%2 = 0 := by omega
theorem mod_odd (i : ℕ) : (2*i+1)%2 = 1 := by omega
theorem div_even (i : ℕ) : (2*i)/2 = i := by omega
theorem div_odd (i : ℕ) : (2*i+1)/2 = i := by omega

theorem form_grow (d : ℕ) (M : Table) (x y : ℕ → A)
    (h : ∀ i j, star (x (2*i))*x (2*j) + star (x (2*i+1))*x (2*j+1) = star (y i)*y j) :
    form (2*d) (grow M) x = form d M y := by
  rw [form,split_sum,form]
  refine sum_congr rfl fun i _ => ?_
  rw [split_sum,split_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [grow,mod_even,mod_odd,div_even,div_odd,zero_ne_one,one_ne_zero,if_false,if_true,
    Int.cast_zero,zero_smul,zero_add,add_zero,← smul_add,h]

theorem form_keep (d : ℕ) (M : Table) (x : ℕ → A) :
    form (2*d) (keep d M) x = form d M x := by
  have cut (f : ℕ → A) (h : ∀ i, d ≤ i → f i = 0) :
      ∑ i ∈ range (2*d), f i = ∑ i ∈ range d, f i := by
    rw [two_mul,sum_range_add,sum_eq_zero (s:=range d) (f:=fun i => f (d+i))
      (fun i _ => h _ (by omega)),add_zero]
  rw [form,form,cut]
  · refine sum_congr rfl fun i hi => ?_
    rw [cut]
    · refine sum_congr rfl fun j hj => ?_
      rw [keep,if_pos ⟨mem_range.mp hi,mem_range.mp hj⟩]
    · intro j hj
      simp [keep,not_lt.mpr hj]
  · intro i hi
    simp [keep,not_lt.mpr hi]

theorem form_jump (w d : ℕ) (hd : 0 < d) (x : ℕ → A) (u : A)
    (ht : ∀ i < d, toggle w i < d)
    (hs : ∀ i < d, x (2*i+1)*u = x (2*toggle w i+1)) :
    form (2*d) (jump w) x =
      (50000000:ℝ) • ((∑ i ∈ range d, star (x (2*i+1))*x (2*i+1)) * (1-u)) -
        (12387500:ℝ) • (star (x 1)*x 1) := by
  rw [form,split_sum]
  have row (i : ℕ) (hi : i ∈ range d) :
      (∑ j ∈ range (2*d), (jump w (2*i) j : ℝ) • (star (x (2*i))*x j)) +
      (∑ j ∈ range (2*d), (jump w (2*i+1) j : ℝ) • (star (x (2*i+1))*x j)) =
      (50000000:ℝ) • (star (x (2*i+1))*x (2*i+1)*(1-u)) -
        (if i = 0 then (12387500:ℝ) • (star (x 1)*x 1) else 0) := by
    rw [split_sum,split_sum]
    have hg := mem_range.mpr (ht i (mem_range.mp hi))
    simp only [jump,mod_even,mod_odd,div_even,div_odd,zero_ne_one,false_and,true_and,
      if_false,if_true,Int.cast_zero,zero_smul,zero_add,add_zero,sum_const_zero,link,
      Int.cast_sub,Int.cast_ite,Int.cast_ofNat,sub_smul,ite_smul,sum_sub_distrib,
      sum_ite_eq,if_pos hi,if_pos hg]
    rw [← hs i (mem_range.mp hi),← mul_assoc,mul_sub,mul_one,smul_sub]
    by_cases e : i = 0
    · subst i; simp [hd]
    simp [e]
  rw [sum_congr rfl row,sum_sub_distrib,← smul_sum,← sum_mul,sum_ite_eq',if_pos (mem_range.mpr hd)]

end Pin

open Pin
namespace Pair

variable [PartialOrder A] [StarOrderedRing A] (C : Pair T) (a : ℤ)

theorem col_mass (k w : ℕ) (h : k+w < N) :
    ∑ i ∈ range (2^w), star (C.col a (k+w) i)*C.col a (k+w) i = C.q.V a k := by
  induction w with
  | zero =>
    rw [pow_zero,sum_range_one,Nat.add_zero,C.col_first,ps (C.q.vP ..),pm (C.q.vP ..)]
  | succ w ih =>
    rw [pow_succ',split_sum,← Nat.add_assoc]
    exact (sum_congr rfl fun i _ => C.col_parseval a _ i i h).trans (ih (by omega))

theorem col_link {k w : ℕ} (hw : 1 ≤ w) (hi : w = 1 → k = 0)
    (h : k+w+1 < N) :
    form (2*2^w) (jump w) (C.col a (k+w+1)) =
      (100000000:ℝ) • (C.q.V a k * C.h0 (a+↑(k+w-1:ℕ))) -
        (12387500:ℝ) • C.fail a (k+w) := by
  let u := C.reflection (a+↑(k+w-1:ℕ))
  have hl (i : ℕ) (b : i < 2^w) : toggle w i < 2^w := by
    rcases w with _|_|w
    · omega
    · simp only [toggle,if_true]; norm_num
    · rw [toggle,if_neg (by omega)]
      rw [pow_add] at b ⊢
      norm_num at b ⊢
      omega
  have hs (i : ℕ) (b : i < 2^w) :
      C.col a (k+w+1) (2*i+1)*u = C.col a (k+w+1) (2*toggle w i+1) := by
    rw [C.col_odd,C.col_odd,mul_assoc]
    congr 1
    rcases w with _|_|w
    · omega
    · have t := hi rfl
      subst k
      norm_num [u,toggle] at b ⊢
      simpa only [turn,show 2*(i/2)+(1-i%2) = 1-i by omega] using C.col_switch a 0 (by omega) i
    · change C.col a (k+w+2) i * u = _
      rw [show u = C.reflection (a+↑(k+w:ℕ)+1) by unfold u; congr 1; omega,
        C.col_double a (k+w) (by omega),toggle,if_neg (by omega)]
      rfl
  rw [form_jump w _ (by positivity) _ u hl hs]
  have e := C.col_mass a k w (by omega)
  have z := C.col_odd_sq a (k+w) 0 h
  rw [C.col_first,ps (C.q.vP ..),pm (C.q.vP ..)] at z
  simp only [C.col_odd_sq a (k+w) _ h,← sum_mul,e]
  change star (C.col a (k+w+1) 1) * C.col a (k+w+1) 1 = _ at z
  rw [z,fail]
  have c : Commute (C.p.e (a+↑(k+w-1:ℕ))) (C.q.e (a+↑(k+w:ℕ))) :=
    C.distant (by omega) (by omega)
  rw [h0,show a+↑(k+w-1:ℕ)+1 = a+↑(k+w:ℕ) by omega,(negLR c).eq,← mul_assoc]
  simp only [u,reflection,mul_sub,mul_one,mul_smul_comm]
  module

/-- The excess over the desired gap after clearing denominators. -/
def excess (n : ℕ) := (100000000:ℝ) • C.pinned a n -
  (12387500:ℝ) • (1-C.q.V a n)

theorem excess_succ {n : ℕ} (hn : 1 ≤ n) :
    C.excess a (n+1) = C.excess a n +
      ((100000000:ℝ) • C.h0 (a+↑(n-1:ℕ)) - (12387500:ℝ) • C.fail a n) := by
  rw [excess,excess,C.count_succ,pinned,pinned,show n+1-1=n-1+1 by omega,C.Hs]
  module

theorem grow_excess {k w : ℕ} (hw : 1 ≤ w) (hi : w = 1 → k = 0)
    (h : k+w+1 < N) (M : Table) :
    form (2*2^w) (advance w M) (C.col a (k+w+1)) =
      form (2^w) M (C.col a (k+w)) +
      ((100000000:ℝ) • (C.q.V a k * C.h0 (a+↑(k+w-1:ℕ))) -
        (12387500:ℝ) • C.fail a (k+w)) := by
  unfold advance
  rw [form_add,form_grow _ _ _ _ (fun i j => C.col_parseval a _ i j h),
    C.col_link a hw hi h]

theorem excess_form (n : ℕ) (hn : 1 ≤ n) (h : n < N) :
    form (2^n) (base n) (C.col a n) = C.excess a n := by
  induction n,hn using Nat.le_induction with
  | base =>
    have e := C.col_odd_sq a 0 0 h
    change star (C.col a 1 1) * C.col a 1 1 = star (1:A)*1*(1-C.q.e (a+↑(0:ℕ))) at e
    simp only [Nat.cast_zero,add_zero,star_one,one_mul] at e
    norm_num [form,base,sum_range_succ,e,excess,pinned]
    module
  | succ n hn ih =>
    have e := C.grow_excess a (k:=0) hn (fun _ => rfl) (by omega) (base n)
    rw [zero_add,Cells.V0,one_mul] at e
    rw [pow_succ',C.excess_succ a hn,← ih (by omega),← e]
    cases n with
    | zero => omega
    | succ n => rfl

set_option maxHeartbeats 800000 in
theorem credit_le (k : ℕ) (h : k+7 < N) :
    form 128 credit (C.col a (k+7)) ≤ C.excess a (k+7) := by
  induction k with
  | zero =>
    have z := checked (by decide) (by decide) initial_ok (C.col a 7)
    unfold initial at z
    rw [form_sub,sub_nonneg] at z
    exact z.trans_eq (C.excess_form a 7 (by omega) h)
  | succ k ih =>
    have z := checked (by decide) (by decide) step_ok (C.col a (k+7+1))
    unfold step at z
    rw [form_sub,sub_nonneg] at z
    rw [show 256 = 2*128 by rfl,form_keep,show 128 = 2^7 by rfl,
      C.grow_excess a (k:=k) (w:=7) (by decide) (by omega) (by omega)] at z
    rw [show k+1+7=k+7+1 by omega,C.excess_succ a (by omega)]
    apply z.trans
    apply add_le_add (ih (by omega))
    apply sub_le_sub _ le_rfl
    apply smul_le_smul_of_nonneg_left _ (by norm_num)
    have c : Commute (C.q.V a k) (C.p.e (a+↑(k+7-1:ℕ))) :=
      C.q.Vcom fun j _ _ => (C.behind (by omega) (by omega)).symm
    exact ord_self (C.q.vP ..) ((negR c).mul_right (negR (C.q.comV ..)))
      (C.h0_pos (by omega) _)

/-- The 7-bond certificate improves the directed comparison to 991/8000. -/
theorem pin_gap_strong (n : ℕ) (hn : 1 ≤ n) (h : n < N) :
    (991/8000:ℝ) • (1-C.q.V a n) ≤ C.pinned a n := by
  have z : 0 ≤ C.excess a n := by
    by_cases hw : n < 7
    · rw [← C.excess_form a n hn h]
      interval_cases n
      · exact checked (by decide) (by decide) base1_ok _
      · exact checked (by decide) (by decide) base2_ok _
      · exact checked (by decide) (by decide) base3_ok _
      · exact checked (by decide) (by decide) base4_ok _
      · exact checked (by decide) (by decide) base5_ok _
      · exact checked (by decide) (by decide) base6_ok _
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hw)
    exact (checked (by decide) (by decide) credit_ok _).trans (C.credit_le a k h)
  apply le_of_smul_le_smul_left _ (show (0:ℝ)<100000000 by norm_num)
  rw [smul_smul,show (100000000:ℝ)*(991/8000)=12387500 by norm_num]
  exact sub_nonneg.mp z

theorem pin_gap (n : ℕ) (hn : 1 ≤ n) (h : n < N) :
    (3/25:ℝ) • (1-C.q.V a n) ≤ C.pinned a n :=
  (smul_le_smul_of_nonneg_right (by norm_num : (3/25:ℝ) ≤ 991/8000)
    (C.q.vP a n).one_sub.nonneg).trans (C.pin_gap_strong a n hn h)

end Pair
end
end Theory.KitaevStrict
