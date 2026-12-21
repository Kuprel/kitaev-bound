import Kitaev.Stages.Columns

/-!
# Applying a local polynomial to an integer column

Evaluate an expression in site involutions and Majorana generators twice.
The operator interpretation acts on the full chain. The integer
interpretation acts on columns of size 2^n. Their agreement follows
from the action on the two types of generators.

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

inductive Formula where
  | one
  | b (j : ℕ)
  | z (j : ℕ)
  | add (x y : Formula)
  | mul (x y : Formula)
  | scale (k : ℤ) (x : Formula)
  | move (l : ℕ) (x : Formula)

namespace Formula

def width : Formula → ℕ
  | one => 0
  | b j | z j => j+1
  | add x y | mul x y => max x.width y.width
  | scale _ x => x.width
  | move l x => l+x.width

def mass : Formula → ℤ
  | one | b _ | z _ => 1
  | add x y => x.mass + y.mass
  | mul x y => x.mass * y.mass
  | scale k x => |k| * x.mass
  | move _ x => x.mass

def op (N : ℕ) [NeZero N] : Formula → ℕ → Register N
  | one,_ => 1
  | b j,a => B N ↑(a+j)
  | z j,a => Z N ↑(a+j)
  | add x y,a => x.op N a + y.op N a
  | mul x y,a => x.op N a * y.op N a
  | scale k x,a => k • x.op N a
  | move l x,a => x.op N (a+l)

def run (n : ℕ) : Formula → ℕ → (ℕ → ℤ) → ℕ → ℤ
  | one,_,w,i => w i
  | b j,a,w,i => phase n (a+j) i * w (toggle n (a+j) i)
  | z j,a,w,i => bit n (a+j) i * w i
  | add x y,a,w,i => x.run n a w i + y.run n a w i
  | mul x y,a,w,i => x.run n a (y.run n a w) i
  | scale k x,a,w,i => k * x.run n a w i
  | move l x,a,w,i => x.run n (a+l) w i

variable {n i a : ℕ}

theorem mass_nn (x : Formula) : 0 ≤ x.mass := by
  induction x <;> rw [mass] <;> first | assumption | positivity

theorem run_bound (x : Formula) {w : ℕ → ℤ} {d : ℤ} (hw : ∀ i, |w i| ≤ d) (i : ℕ) :
    |x.run n a w i| ≤ x.mass * d := by
  induction x generalizing w d i a with
  | one => simpa [run,mass] using hw i
  | b j => simp only [run,mass,abs_mul,(sign_bound ..).1,one_mul]; exact hw _
  | z j => simp only [run,mass,abs_mul,(sign_bound ..).2,one_mul]; exact hw _
  | add x y u v =>
    rw [run,mass,add_mul];exact (abs_add_le ..).trans (add_le_add (u hw i) (v hw i))
  | mul x y u v => rw [run,mass,mul_assoc];exact u (v hw) _
  | scale k x u =>
    rw [run,mass,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (u hw _) (abs_nonneg _)
  | move l x u => exact u hw _

def basis (j i : ℕ) : ℤ := if i=j then 1 else 0
def matrix (n : ℕ) (x : Formula) (a i j : ℕ) := x.run n a (basis j) i

theorem matrix_abs (x : Formula) (j : ℕ) : |x.matrix n a i j| ≤ x.mass := by
  simpa only [matrix,mul_one] using x.run_bound (n:=n) (a:=a) (w:=basis j) (d:=1)
    (by intro t;unfold basis;split <;> simp) i

theorem run_sum (x : Formula) (d : ℕ) (v : ℕ → ℕ → ℤ) (w : ℕ → ℤ) (i : ℕ) :
    x.run n a (fun k => ∑ j ∈ range d, v j k * w j) i =
      ∑ j ∈ range d, x.run n a (v j) i * w j := by
  induction x generalizing a i v with
  | one => rfl
  | b j => simp only [run,mul_sum,mul_assoc]
  | z j => simp only [run,mul_sum,mul_assoc]
  | add x y u e => simp only [run,u,e,add_mul,sum_add_distrib]
  | mul x y u e =>
    rw [run,show y.run n a (fun k => ∑ j ∈ range d, v j k * w j) =
      (fun k => ∑ j ∈ range d, y.run n a (v j) k * w j) by funext k;exact e v k]
    exact u (fun j => y.run n a (v j)) i
  | scale k x u => simp only [run,u,mul_sum,mul_assoc]
  | move l x u => exact u v i

theorem run_agree (x : Formula) {v w : ℕ → ℤ} (e : ∀ k < 2^n, v k = w k)
    (hi : i < 2^n) : x.run n a v i = x.run n a w i := by
  induction x generalizing a i v w with
  | one => exact e i hi
  | b j => rw [run,run,e _ (toggle_lt n (a+j) i hi)]
  | z j => rw [run,run,e i hi]
  | add x y u r => rw [run,run,u e hi,r e hi]
  | mul x y u r => rw [run,run];exact u (fun _ h => r e h) hi
  | scale k x u => rw [run,run,u e hi]
  | move l x u => exact u e hi

theorem run_eq (x : Formula) (w : ℕ → ℤ) (hi : i < 2^n) :
    x.run n a w i = ∑ j ∈ range (2^n), x.matrix n a i j * w j := by
  rw [← show x.run n a (fun k => ∑ j ∈ range (2^n), basis j k*w j) i =
      ∑ j ∈ range (2^n), x.matrix n a i j * w j from x.run_sum _ basis w i]
  apply x.run_agree _ hi
  intro k hk
  simp [basis,ite_mul,hk]

theorem vec_op (x : Formula) (hN : n ≤ N) (hx : a+x.width ≤ n) (hi : i < 2^n) :
    vec N n i * x.op N a = ∑ j ∈ range (2^n), x.matrix n a i j • vec N n j := by
  induction x generalizing a i with
  | one => simp [op,matrix,run,basis,ite_smul,hi]
  | b j =>
    rw [op,act_B (j:=a+j) (by rw [width] at hx;omega) hN]
    simp [matrix,run,basis,mul_ite,ite_smul,toggle_lt n (a+j) i hi]
  | z j =>
    rw [op,act_Z (j:=a+j) (by rw [width] at hx;omega) hN]
    simp [matrix,run,basis,mul_ite,ite_smul,hi]
  | add x y u v =>
    rw [width] at hx
    rw [op,mul_add,u (by omega) hi,v (by omega) hi]
    simp only [matrix,run,add_smul,sum_add_distrib]
  | mul x y u v =>
    rw [width] at hx
    rw [op,← mul_assoc,u (by omega) hi,sum_mul]
    simp_rw [smul_mul_assoc]
    rw [sum_congr rfl (g:=fun k => x.matrix n a i k •
      ∑ j ∈ range (2^n), y.matrix n a k j • vec N n j)
      (fun k hk => congrArg (_ • ·) (v (by omega) (mem_range.mp hk)))]
    simp only [smul_sum,smul_smul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_smul]
    exact congrArg (· • vec N n j) (x.run_eq (a:=a) (y.run n a (basis j)) hi).symm
  | scale k x u =>
    rw [width] at hx
    rw [op,mul_smul_comm,u hx hi]
    simp only [matrix,run,smul_sum,smul_smul]
  | move l x u => rw [width] at hx;exact u (by omega) hi
end Formula

end Rotor

end
end Theory.KitaevStrict.JW.Stages
