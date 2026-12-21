import Kitaev.Stages.Heights

/-!
Rational cosine enclosures away from the center, using four angle doublings.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Pulse
open Finset

theorem tight_node {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/10) :
    |node x| ≤ 1 ∧ |cos (2*x) - node x| ≤ 2/10^15 := by
  obtain ⟨hn,hl,hg⟩ := sinc_between hx (by linarith)
  have hm : minor x ≤ 1 := hl.trans ((le_abs_self _).trans (abs_sinc_le_one _))
  have hs : sinc x ≤ 1 := (le_abs_self _).trans (abs_sinc_le_one _)
  have k : sinc x - minor x ≤ x^8/362880 := by
    have z := (le_abs_self _).trans hg
    rw [major] at z
    linarith
  have p : 0 ≤ x*minor x := mul_nonneg hx hn
  have q : x*minor x ≤ 1 := mul_le_one₀ (by linarith) hn hm
  constructor
  · rw [node,abs_le]
    constructor <;> linarith [sq_nonneg (x*minor x),pow_le_one₀ p q (n:=2)]
  have a : cos (2*x) - node x = -(2*x^2*((sinc x-minor x)*(sinc x+minor x))) := by
    rw [node,cos_two_mul',← sinc_mul]
    have u := sin_sq_add_cos_sq x
    rw [← sinc_mul] at u
    linarith
  rw [a,abs_neg,abs_of_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (sub_nonneg.mpr hl) (by linarith)))]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul k (by linarith : sinc x+minor x ≤ 2) (by linarith) (by positivity))
    (by positivity : 0 ≤ 2*x^2)).trans
  linarith [pow_le_pow_left₀ hx hu 10]


def baseD : ℕ := 5040*32768^6
def baseN (i : ℕ) : ℤ :=
  baseD + 42*32768^2*(i:ℤ)^4 - (840*32768^4*(i:ℤ)^2 + (i:ℤ)^6)

def doubleD : ℕ → ℕ
  | 0 => (32768*baseD)^2
  | n+1 => (doubleD n)^2

def doubleN (i : ℕ) : ℕ → ℤ
  | 0 => doubleD 0 - 2*((i:ℤ)*baseN i)^2
  | n+1 => 2*(doubleN i n)^2 - doubleD (n+1)

def gridCos (i n : ℕ) : ℝ := (doubleN i n:ℝ)/doubleD n

theorem doubleD_pos (n : ℕ) : 0 < doubleD n := by
  induction n with
  | zero => rw [doubleD];unfold baseD;positivity
  | succ n ih => rw [doubleD];positivity

theorem grid_zero (i : ℕ) : gridCos i 0 = node (mesh i / 64) := by
  unfold gridCos
  rw [doubleN,doubleD]
  unfold node mesh minor baseN baseD
  push_cast
  ring

theorem grid_next (i n : ℕ) : gridCos i (n+1) = 2*(gridCos i n)^2 - 1 := by
  have dp : 0 < (doubleD n:ℝ) := by exact_mod_cast doubleD_pos n
  unfold gridCos
  rw [doubleN,doubleD]
  push_cast
  field_simp

theorem grid_close {i : ℕ} (h : i ≤ 3072) (n : ℕ) :
    |gridCos i n| ≤ 1 ∧
    |cos (2^n*(mesh i/32)) - gridCos i n| ≤ 4^n*(2/10^15) := by
  induction n with
  | zero =>
    rw [grid_zero,pow_zero,pow_zero,one_mul,one_mul,show mesh i/32=2*(mesh i/64) by ring]
    exact tight_node (by unfold mesh;positivity) (by
      have p : (i:ℝ) ≤ 3072 := by exact_mod_cast h
      unfold mesh
      linarith)
  | succ n ih =>
    rw [grid_next,pow_succ' (2:ℝ) n,show (2:ℝ)*2^n*(mesh i/32)=2*(2^n*(mesh i/32)) by ring,cos_two_mul]
    refine ⟨?_,?_⟩
    · have w := pow_le_one₀ (abs_nonneg _) ih.1 (n:=2)
      rw [sq_abs] at w
      rw [abs_le]
      constructor <;> linarith [sq_nonneg (gridCos i n)]
    set z := cos (2^n*(mesh i/32))
    rw [show 2*z^2-1-(2*(gridCos i n)^2-1) = 2*(z-gridCos i n)*(z+gridCos i n) by ring,
      abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have w : |z+gridCos i n| ≤ 2 := (abs_add_le ..).trans (by linarith [show |z| ≤ 1 from abs_cos_le_one _,ih.1])
    apply (mul_le_mul (mul_le_mul_of_nonneg_left ih.2 (by norm_num)) w (abs_nonneg _) (by positivity)).trans_eq
    rw [pow_succ (4:ℝ) n]
    ring

def snaps : ℕ := 10^13
def snap (i : ℕ) : ℤ := doubleN i 4 * snaps / doubleD 4
def approxCos (i : ℕ) : ℝ := (snap i:ℝ)/snaps

theorem rounded_cos {i : ℕ} (h : i ≤ 3072) :
    |approxCos i| ≤ 1 ∧ |cos (mesh i/2) - approxCos i| ≤ 1/10^12 := by
  obtain ⟨hp,he⟩ := grid_close h 4
  rw [show (2:ℝ)^4*(mesh i/32)=mesh i/2 by ring] at he
  have a : 0 < (doubleD 4:ℤ) := by exact_mod_cast doubleD_pos 4
  have d : 0 < (doubleD 4:ℝ) := by exact_mod_cast doubleD_pos 4
  have b := Int.ediv_mul_le (doubleN i 4 * snaps) a.ne'
  have c := Int.lt_ediv_add_one_mul_self (doubleN i 4 * snaps) a
  have low : (snap i:ℝ)*doubleD 4 ≤ (doubleN i 4:ℝ)*snaps := by exact_mod_cast b
  have high : (doubleN i 4:ℝ)*snaps < ((snap i:ℝ)+1)*doubleD 4 := by exact_mod_cast c
  have k : 0 < (snaps:ℝ) := by norm_num [snaps]
  have l : approxCos i ≤ gridCos i 4 := (div_le_div_iff₀ k d).mpr low
  have u : gridCos i 4 < approxCos i + 1/10^13 := by
    rw [approxCos,show (10:ℝ)^13 = snaps by norm_num [snaps],← add_div]
    exact (div_lt_div_iff₀ d k).mpr high
  rw [abs_le] at hp he
  rw [abs_le,abs_le]
  refine ⟨⟨?_,l.trans hp.2⟩,by constructor <;> linarith⟩
  have p : -(doubleD 4:ℝ) ≤ doubleN i 4 := by
    have q := (le_div_iff₀ d).mp hp.1
    linarith
  have q : -(doubleD 4:ℤ) ≤ doubleN i 4 := by exact_mod_cast p
  have v : -(snaps:ℤ) ≤ snap i := by
    rw [snap,Int.le_ediv_iff_mul_le a]
    rw [neg_mul,mul_comm (snaps:ℤ),← neg_mul]
    exact mul_le_mul_of_nonneg_right q (by positivity)
  rw [approxCos,le_div_iff₀ k,neg_mul,one_mul]
  exact_mod_cast v

end Pulse

end
end Theory.KitaevStrict.JW.Stages
