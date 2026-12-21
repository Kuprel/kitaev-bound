import Kitaev.Stages.BitMasks

/-!
# Expansion of local formulas into signed permutations
-/

set_option autoImplicit false
namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula.Words

inductive Poly
  | entry (code : ℕ) (weight : ℤ)
  | plus (x y : Poly)

namespace Poly

def eval : Poly → (ℕ → ℤ) → ℕ → ℤ
  | entry k c, w, i => c * action k w i
  | plus x y, w, i => x.eval w i + y.eval w i

def scaleBy (c : ℤ) : Poly → Poly
  | entry k d => entry k (c*d)
  | plus x y => plus (scaleBy c x) (scaleBy c y)

def applyLeft (k : ℕ) (c : ℤ) : Poly → Poly
  | entry l d => entry (prodKey k l) (c*d*signFactor k l)
  | plus x y => plus (applyLeft k c x) (applyLeft k c y)

def times : Poly → Poly → Poly
  | entry k c, q => applyLeft k c q
  | plus x y, q => plus (times x q) (times y q)

theorem scale_eval (x : Poly) (c : ℤ) (w : ℕ → ℤ) (i : ℕ) :
    (x.scaleBy c).eval w i = c*x.eval w i := by
  induction x <;> simp only [scaleBy,eval,mul_add,mul_assoc, *]

theorem left_eval (x : Poly) (k : ℕ) (c : ℤ) (w : ℕ → ℤ) (i : ℕ) :
    (x.applyLeft k c).eval w i = c * action k (x.eval w) i := by
  induction x with
  | entry l d =>
    rw [applyLeft,eval]
    have h : action k ((entry l d).eval w) i = d * action k (action l w) i := by
      simp only [action,eval]
      ring
    rw [h,action_mul]
    ring
  | plus x y h g =>
    rw [applyLeft,eval,h,g,action,action,action,eval]
    ring

theorem times_eval (x y : Poly) (w : ℕ → ℤ) (i : ℕ) :
    (x.times y).eval w i = x.eval (y.eval w) i := by
  induction x <;> simp only [times,eval,left_eval, *]

theorem congr_eval (x : Poly) {w v : ℕ → ℤ} (h : ∀ i < 512, w i = v i)
    {i : ℕ} (hi : i < 512) : x.eval w i = x.eval v i := by
  induction x with
  | entry k c =>
    rw [eval,eval,action,action,h _ (Nat.xor_lt_two_pow (n:=9) (flip_lt k) hi)]
  | plus x y a b => rw [eval,eval,a,b]

end Poly

def expand : Formula → ℕ → Poly
  | one,_ => .entry 0 1
  | b j,a => .entry (bKey (a+j)) 1
  | z j,a => .entry (zKey (a+j)) 1
  | add x y,a => .plus (expand x a) (expand y a)
  | mul x y,a => (expand x a).times (expand y a)
  | scale k x,a => (expand x a).scaleBy k
  | move l x,a => expand x (a+l)

theorem expand_eq (x : Formula) {a : ℕ} (hw : a+x.width ≤ 9)
    (w : ℕ → ℤ) {i : ℕ} (hi : i < 512) :
    (expand x a).eval w i = x.run 9 a w i := by
  induction x generalizing a w i with
  | one => rw [expand,Poly.eval,one_mul,action_one,run]
  | b j =>
    rw [width] at hw
    rw [expand,Poly.eval,one_mul,(action_generators hi (show a+j < 9 by omega) w).1,run]
  | z j =>
    rw [width] at hw
    rw [expand,Poly.eval,one_mul,(action_generators hi (show a+j < 9 by omega) w).2,run]
  | add x y u v =>
    rw [width] at hw
    rw [expand,Poly.eval,run,u (by omega) w hi,v (by omega) w hi]
  | mul x y u v =>
    rw [width] at hw
    rw [expand,Poly.times_eval,run]
    exact ((expand x a).congr_eval (fun _ hj => v (by omega) w hj) hi).trans (u (by omega) _ hi)
  | scale c x u => rw [width] at hw; rw [expand,Poly.scale_eval,run,u hw w hi]
  | move j x u => rw [width] at hw; exact u (by omega) w hi

def fromSeries : Series → Poly
  | .tip k => .entry (k%2^18) (coeff k)
  | .join x y => .plus (fromSeries x) (fromSeries y)

theorem fromSeries_eval (x : Series) (i : ℕ) :
    (fromSeries x).eval place i = readRow i x := by
  induction x <;> simp only [fromSeries,Poly.eval,readRow,value_eq,trim, *]

end Theory.KitaevStrict.JW.Stages.Rotor.Formula.Words
