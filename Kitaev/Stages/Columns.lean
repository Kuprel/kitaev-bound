import Kitaev.Upper.PinLift
import Kitaev.Upper.Normalization

/-!
# A real signed representation on an interval

Start from the simultaneous +1 eigenspace of the site involutions.
Removing the last site gives a two-term recursion. The signs keep
track of the Majorana operators crossing the preceding sites.

-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
open Finset
variable {N : ℕ} [NeZero N]

def headP (N : ℕ) [NeZero N] (j : ℕ) := plusP (Z N j)

theorem head_proj (N : ℕ) [NeZero N] (j : ℕ) : IsStarProjection (headP N j) :=
  plus_proj (Zs _) (Zsq _)

theorem cross (N : ℕ) [NeZero N] (j : ℕ) : B N j * Z N j = -(Z N j * B N j) := by
  simpa only [Z, add_zero] using B_anti (N:=N) 0 (j:ℤ) Complex.I

theorem top (N : ℕ) [NeZero N] (j : ℕ) : headP N j * Z N j = headP N j := by
  simp only [headP,plusP,smul_mul_assoc,add_mul,one_mul,Zsq,add_comm]

def vec (N : ℕ) [NeZero N] : ℕ → ℕ → Register N
  | 0,_ => 1
  | n+1,i => if i%2=0 then headP N n * vec N n (i/2)
    else headP N n * B N n * vec N n (i/2)

theorem ve (n i : ℕ) :
    vec N (n+1) (2*i) = headP N n * vec N n i := by rw [vec,if_pos (by omega),Pin.div_even]

theorem vo (n i : ℕ) :
    vec N (n+1) (2*i+1) = headP N n * B N n * vec N n i := by
  rw [vec,if_neg (by omega),Pin.div_odd]

theorem parse (n : ℕ) : ∑ i ∈ range (2^n), star (vec N n i) * vec N n i = 1 := by
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    rw [pow_succ', Pin.split_sum,← ih]
    have g : B N n * headP N n * B N n = 1 - headP N n :=
      plus_anti (cross N n) (Bsq _)
    apply sum_congr rfl
    intro i _
    rw [ve,vo,star_mul,star_mul,star_mul,Bs,ps (head_proj _ _),
      ← mul_assoc,← mul_assoc _ (headP N n * B N n),mul_assoc _ (headP N n) (headP N n),
      pm (head_proj _ _),mul_assoc _ (B N n * headP N n) (_ *_),
      mul_assoc (B N n),← mul_assoc (headP N n),pm (head_proj _ _),← mul_assoc (B N n),g]
    noncomm_ring

def sign : ℕ → ℕ → ℤ
  | 0,_ => 1
  | n+1,i => if i%2=0 then sign n (i/2) else -sign n (i/2)

theorem sign_cases (n i : ℕ) : sign n i = 1 ∨ sign n i = -1 := by
  induction n generalizing i with
  | zero => simp [sign]
  | succ n ih => have := ih (i/2); rw [sign];split <;> omega

variable {n j : ℕ}

theorem later_Z (hn : n ≤ j) (hN : j < N) (i : ℕ) : Commute (Z N j) (vec N n i) := by
  induction n generalizing i with
  | zero => rw [vec];exact Commute.one_right _
  | succ n ih =>
    have a : Commute (Z N j) (headP N n) :=
      ((Commute.one_right _).add_right (tt_comm ..)).smul_right _
    have b : Commute (Z N j) (B N n) :=
      (B_test (mod_ne (by omega) (by omega)) _).symm
    rw [vec]; split
    · exact a.mul_right (ih (by omega) _)
    exact (a.mul_right b).mul_right (ih (by omega) _)

theorem later_B (hn : n ≤ j) (hN : j < N) (i : ℕ) :
    vec N n i * B N j = sign n i • (B N j * vec N n i) := by
  induction n generalizing i with
  | zero => simp [vec,sign]
  | succ n ih =>
    have a : Commute (B N j) (headP N n) :=
      ((Commute.one_right _).add_right (B_test
        (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) _)).smul_right _
    have b : B N n * B N j = -(B N j * B N n) := BB (mod_ne (by omega) (by omega))
    have z := ih (by omega) (i/2)
    rw [vec,sign]
    split
    · rw [mul_assoc,z,mul_smul_comm,← mul_assoc,← a.eq,mul_assoc]
    rw [mul_assoc,z,mul_smul_comm,← mul_assoc, mul_assoc (headP N n),b,mul_neg,
      ← mul_assoc,← a.eq,neg_mul,smul_neg,neg_smul]
    simp only [mul_assoc]


def bit : ℕ → ℕ → ℕ → ℤ
  | 0,_,_ => 1
  | n+1,j,i => if n=j then (if i%2=0 then 1 else -1) else bit n j (i/2)

def phase : ℕ → ℕ → ℕ → ℤ
  | 0,_,_ => 1
  | n+1,j,i => if n=j then sign n (i/2) else phase n j (i/2)

def toggle : ℕ → ℕ → ℕ → ℕ
  | 0,_,i => i
  | n+1,j,i => if n=j then (if i%2=0 then i+1 else i-1) else 2*toggle n j (i/2)+i%2

theorem toggle_lt (n j i : ℕ) (hi : i < 2^n) : toggle n j i < 2^n := by
  induction n generalizing i with
  | zero => exact hi
  | succ n ih =>
    rw [pow_succ'] at hi ⊢
    have z := ih (i/2) (by omega)
    rw [toggle]
    split_ifs <;> omega

theorem sign_bound (n j i : ℕ) : |phase n j i| = 1 ∧ |bit n j i| = 1 := by
  induction n generalizing i with
  | zero => simp [phase,bit]
  | succ n ih =>
    rw [phase,bit]
    by_cases v : n=j
    · rw [if_pos v,if_pos v]
      rcases sign_cases n (i/2) with h|h <;> rw [h] <;> split <;> norm_num
    simpa only [if_neg v] using ih (i/2)

theorem act_Z (hj : j < n) (hN : n ≤ N) (i : ℕ) :
    vec N n i * Z N j = bit n j i • vec N n i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [vec,bit]
    by_cases v : n=j
    · subst j
      have a := (later_Z (N:=N) (le_refl n) (by omega) (i/2)).eq
      rw [if_pos rfl]
      split
      · rw [mul_assoc,← a,← mul_assoc,top,one_smul]
      rw [mul_assoc,← a,← mul_assoc,mul_assoc (headP N n),cross,mul_neg,
        ← mul_assoc,top,neg_mul,neg_smul,one_smul]
    rw [if_neg v]
    split <;> rw [mul_assoc,ih (by omega) (by omega),mul_smul_comm]

theorem act_B (hj : j < n) (hN : n ≤ N) (i : ℕ) :
    vec N n i * B N j = phase n j i • vec N n (toggle n j i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [vec,phase,toggle]
    by_cases v : n=j
    · subst j
      have a := later_B (N:=N) (le_refl n) (by omega) (i/2)
      rw [if_pos rfl,if_pos rfl]
      split
      next h =>
        rw [mul_assoc,a,mul_smul_comm,← mul_assoc,show i+1=2*(i/2)+1 by omega,vo]
      next h =>
        rw [mul_assoc,a,mul_smul_comm,← mul_assoc,mul_assoc (headP N n),Bsq,mul_one,
          show i-1=2*(i/2) by omega,ve]
    rw [if_neg v,if_neg v]
    split
    next h => rw [mul_assoc,ih (by omega) (by omega),mul_smul_comm,h,add_zero,ve]
    next h =>
      rw [mul_assoc,ih (by omega) (by omega),mul_smul_comm,show i%2=1 by omega,vo]

end Rotor

end
end Theory.KitaevStrict.JW.Stages
