import Kitaev.Upper.Normalization

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Commutators and binary pinching -/

section Basic
variable {A : Type*} [CStarAlgebra A] {g t x y : A}

def br (x y : A) := x*y-y*x

theorem br_eq (h : Commute x y) : br x y = 0 := sub_eq_zero.mpr h.eq
theorem br_rev (x y : A) : br y x = -(br x y) := (neg_sub ..).symm
theorem br_norm (x y : A) : ‖br x y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  apply (norm_sub_le ..).trans
  linarith [norm_mul_le x y,norm_mul_le y x]

theorem br_sub (g x y : A) : br g (x-y) = br g x - br g y := by
  unfold br; noncomm_ring

theorem br_sub' (x y g : A) : br (x-y) g = br x g - br y g := by
  unfold br; noncomm_ring

theorem br_add (g x y : A) : br g (x+y) = br g x + br g y := by
  unfold br; noncomm_ring

theorem br_add' (x y g : A) : br (x+y) g = br x g + br y g := by
  unfold br; noncomm_ring

theorem br_smul (g x : A) (a : ℝ) : br g (a • x) = a • br g x := by
  rw [br,br,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem br_mul (g x y : A) : br g (x*y) = br g x * y + x * br g y := by
  unfold br; noncomm_ring

theorem br_mul' (x y g : A) : br (x*y) g = x * br y g + br x g * y := by
  unfold br; noncomm_ring

theorem br_sum {ι : Type*} (s : Finset ι) (f : ι → A) (g : A) :
    br g (∑ j ∈ s, f j) = ∑ j ∈ s, br g (f j) := by
  simp only [br,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem br_sum' {ι : Type*} (s : Finset ι) (f : ι → A) (g : A) :
    br (∑ j ∈ s, f j) g = ∑ j ∈ s, br (f j) g := by
  simp only [br,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem unit_norm (hu : star x * x = 1) : ‖x‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h|h
  · rw [Subsingleton.elim x 0,norm_zero];norm_num
  have t := CStarRing.norm_star_mul_self (x := x)
  rw [hu,norm_one] at t
  nlinarith

theorem normL (hx : ‖x‖ ≤ 1) (y : A) : ‖x * y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)

theorem normR (x : A) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)

theorem unitL (h : star x * x = 1) (y : A) : ‖x * y‖ = ‖y‖ := by
  refine (normL (unit_norm h) _).antisymm ?_
  simpa only [← mul_assoc,h,one_mul] using normL
    (show ‖star x‖ ≤ 1 by rw [norm_star]; exact unit_norm h) (x*y)

theorem unitR (x : A) (h : y * star y = 1) : ‖x * y‖ = ‖x‖ := by
  rw [← norm_star,star_mul,unitL (by rw [star_star,h]),norm_star]

def Compatible (g t : A) : Prop := Commute g t ∨ g*t = -(t*g)

def avg (g x : A) := (1/2:ℝ) • (x + g*x*g)

theorem avg_comm (h : g*g=1) (x : A) : Commute g (avg g x) := by
  show g * _ = _ * g
  rw [avg,mul_smul_comm, smul_mul_assoc,mul_add,← mul_assoc g (g*x),← mul_assoc g g,h,
    one_mul,add_mul, mul_assoc _ g g,h,mul_one, add_comm]

theorem avg_norm (h : ‖g‖ ≤ 1) (x : A) : ‖avg g x‖ ≤ ‖x‖ := by
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith [norm_add_le x (g*x*g),normR (g*x) h,normL h x]

theorem avg_diff (h : ‖g‖ ≤ 1) (e : g*g=1) (x : A) : ‖avg g x - x‖ ≤ ‖br g x‖ := by
  have v : avg g x - x = (1/2:ℝ) • (br g x * g) := by
    rw [avg,br,sub_mul,mul_assoc x,e,mul_one]
    module
  rw [v,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith [normR (br g x) h,norm_nonneg (br g x)]

theorem avg_sa (hg : star g = g) (hx : IsSelfAdjoint x) : IsSelfAdjoint (avg g x) := by
  show star _ = _
  rw [avg,star_smul,star_trivial,star_add,star_mul,star_mul,hg,hx.star_eq,mul_assoc]

theorem sandwich_br (h : Compatible t g) (x : A) :
    ‖br t (g*x*g)‖ = ‖g*br t x*g‖ := by
  have a : br t (g*x*g) = t*g*x*g - g*x*(g*t) := by unfold br; noncomm_ring
  rw [a]
  rcases h with h|h
  · congr 1
    rw [br,mul_sub,sub_mul,mul_assoc g (x*t) g,mul_assoc x,h.eq]
    noncomm_ring
  · rw [h, ← norm_neg (g * br t x * g)]
    congr 1
    rw [br, mul_sub,sub_mul,mul_assoc g (x*t) g,mul_assoc x,h]
    noncomm_ring

theorem avg_br (h : Compatible t g) (hg : ‖g‖ ≤ 1) (x : A) :
    ‖br t (avg g x)‖ ≤ ‖br t x‖ := by
  rw [avg,br_smul,br_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith [norm_add_le (br t x) (br t (g*x*g)), sandwich_br h x,
    normR (g*br t x) hg,normL hg (br t x)]

theorem avg_preserve (h : Compatible t g) (hg : ‖g‖ ≤ 1) (e : Commute t x) :
    Commute t (avg g x) := by
  have u := avg_br h hg x
  rw [br_eq e,norm_zero] at u
  exact sub_eq_zero.mp (norm_le_zero_iff.mp u)

end Basic

namespace JW

variable {N : ℕ} [NeZero N] {g t x : Register N} {i j : ℤ}

def Site (N : ℕ) [NeZero N] (i : ℤ) (g : Register N) := g=B N i ∨ g=C N i
theorem siteB (i : ℤ) : Site N i (B N i) := .inl rfl
theorem siteC (i : ℤ) : Site N i (C N i) := .inr rfl

theorem Site.modEq (h : Site N i g) (e : Int.ModEq N i j) : Site N j g := by
  rw [Site,← Bperiod e, ← Cperiod e]; exact h

theorem Site.shift (h : Site N i g) (j : ℤ) : Site N (j+i) ((JW.shift N).t j g) := by
  rcases h with rfl|rfl <;> simp [Site]

theorem Site.sa (h : Site N i g) : star g = g := by rcases h with rfl|rfl <;> simp
theorem Site.sq (h : Site N i g) : g*g = 1 := by rcases h with rfl|rfl <;> simp
theorem Site.norm (h : Site N i g) : ‖g‖ ≤ 1 := unit_norm (by rw [h.sa,h.sq])

theorem Site.compat (h : Site N i g) (k : Site N j t) : Compatible g t := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl
  · by_cases u : Int.ModEq N i j
    · exact .inl (by rw [Bperiod u]; exact Commute.refl _)
    · exact .inr (BB u)
  · exact .inr (BC ..)
  · exact .inr (CB ..)
  · by_cases u : Int.ModEq N i j
    · exact .inl (by rw [Cperiod u]; exact Commute.refl _)
    · exact .inr (CC u)

theorem PiC (j : ℤ) : C N j * parityOp N = -(parityOp N * C N j) := by
  have a : B N j * Z N j = Complex.I • C N j := by
    rw [Z,test,add_zero,mul_smul_comm,← mul_assoc,Bsq,one_mul]
  apply smul_right_injective (Register N) Complex.I_ne_zero
  dsimp only
  rw [← smul_mul_assoc,smul_neg,← mul_smul_comm,← a,mul_assoc,← (PiZ j).eq,
    ← mul_assoc,PiB,neg_mul,mul_assoc]

theorem Site.anti (h : Site N i g) : g*parityOp N = -(parityOp N * g) := by
  rcases h with rfl|rfl
  · exact PiB _
  · exact PiC _

theorem Site.par (h : Site N i g) : Compatible (parityOp N) g :=
  .inr (by rw [h.anti,neg_neg])

theorem Pi_sq : parityOp N * parityOp N = 1 := by
  suffices ∀ n, stack (Z N) n * stack (Z N) n = 1 from this N
  intro n
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    have c : Commute (Z N n) (stack (Z N) n) := stackC (fun _ _ => tt_comm ..)
    rw [stack,← mul_assoc,mul_assoc _ (Z N n),c.eq,← mul_assoc,ih,one_mul,Zsq]

theorem Pi_norm : ‖parityOp N‖ ≤ 1 := unit_norm (by rw [Pi_self,Pi_sq])

def EvenOp (x : Register N) := Commute (parityOp N) x

theorem EvenOp.avg (ex : EvenOp x) (hg : Site N i g) : EvenOp (KitaevStrict.avg g x) :=
  avg_preserve hg.par hg.norm ex

end JW

end
end Theory.KitaevStrict
