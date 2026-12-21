import Kitaev.Stages.WordProduct
import Kitaev.Stages.RowBound

/-!
# Collect equal signed permutation terms

The two nine-bit masks form an eighteen-bit index. A tree divides the
indices into even and odd at each level. A scalar represents a single
coefficient at index zero, so a zero subtree can always be dropped.
-/

set_option autoImplicit false
namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula.Words

inductive Tree
  | unit (c : ℤ)
  | fork (x y : Tree)


namespace Tree

def matchesTree : Tree → Tree → Bool
  | unit c, unit d => c == d
  | fork a r, fork u v => matchesTree a u && matchesTree r v
  | _,_ => false

theorem matches_eq {x y : Tree} (h : x.matchesTree y = true) : x = y := by
  induction x generalizing y with
  | unit c => cases y <;> simp_all [matchesTree]
  | fork a r hl hr =>
    cases y with
    | unit => contradiction
    | fork u v =>
      rw [matchesTree,Bool.and_eq_true] at h
      rw [hl h.1,hr h.2]

def dot : Tree → (ℕ → ℤ) → ℤ
  | unit c, f => c*f 0
  | fork x y, f => x.dot (fun j => f (2*j)) + y.dot (fun j => f (2*j+1))

def pair (x y : Tree) :=
  match x, y with
  | unit c, unit d => if d == 0 then unit c else fork x y
  | _,_ => fork x y

theorem dot_pair (x y : Tree) (f : ℕ → ℤ) :
    (pair x y).dot f = x.dot (fun j => f (2*j)) + y.dot (fun j => f (2*j+1)) := by
  cases x <;> cases y <;> simp only [pair,dot]
  split <;> simp_all [dot]

def inc (c : ℤ) : Tree → Tree
  | unit d => unit (c+d)
  | fork x y => if c == 0 then fork x y else pair (inc c x) y

theorem dot_inc (c : ℤ) (x : Tree) (f : ℕ → ℤ) :
    (inc c x).dot f = c*f 0 + x.dot f := by
  induction x generalizing f with
  | unit => rw [inc,dot,dot,add_mul]
  | fork x y hx _ =>
    rw [inc]
    split
    · simp_all
    · rw [dot_pair,dot,hx]
      simp [add_assoc]

def merge : Tree → Tree → Tree
  | unit c, y => inc c y
  | fork x y, unit c => inc c (fork x y)
  | fork x y, fork u v => pair (merge x u) (merge y v)

theorem dot_merge (x y : Tree) (f : ℕ → ℤ) :
    (merge x y).dot f = x.dot f + y.dot f := by
  induction x generalizing y f with
  | unit c => rw [merge,dot_inc,dot]
  | fork a r hx hy =>
    cases y with
    | unit c => rw [merge,dot_inc,add_comm]; rfl
    | fork u v =>
      rw [merge,dot_pair,hx,hy,dot,dot]
      abel

def point : ℕ → ℕ → ℤ → Tree
  | 0,_,c => unit c
  | n+1,k,c =>
    if k == 0 || c == 0 then unit c else
      if k%2 == 0 then fork (point n (k/2) c) (unit 0)
      else fork (unit 0) (point n (k/2) c)

theorem dot_point (n k : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    (point n k c).dot f = c*f (k%2^n) := by
  induction n generalizing k f with
  | zero => simp [point,dot,Nat.mod_one]
  | succ n ih =>
    rw [point]
    split
    · rename_i h
      simp only [Bool.or_eq_true,beq_iff_eq] at h
      rcases h with rfl|rfl <;> simp [dot]
    rw [pow_succ',Nat.mod_mul]
    split
    · rename_i h
      simp only [dot,zero_mul,add_zero,ih,beq_iff_eq.mp h,zero_add]
    · rename_i h
      have e : k%2 = 1 := by simp only [beq_iff_eq] at h;omega
      simp only [dot,zero_mul,zero_add,ih,e,add_comm 1]

end Tree

def collect : Poly → Tree
  | .entry k c => Tree.point 18 k c
  | .plus x y => Tree.merge (collect x) (collect y)

theorem collect_eval (x : Poly) (w : ℕ → ℤ) (i : ℕ) :
    (collect x).dot (fun k => action k w i) = x.eval w i := by
  induction x with
  | entry => rw [collect,Tree.dot_point,trim,Poly.eval]
  | plus x y a b => rw [collect,Tree.dot_merge,Poly.eval,a,b]


/-- Equivalent polynomials may be substituted before expanding a product.
This keeps each kernel computation confined to one overlap. -/
def Refines (p q : Poly) := ∀ w i, p.eval w i = q.eval w i

namespace Refines
variable {p q r t : Poly}

theorem direct (p : Poly) : Refines p p := fun _ _ => rfl

theorem add (a : Refines p q) (b : Refines r t) :
    Refines (.plus p r) (.plus q t) := by
  intro w i
  rw [Poly.eval,Poly.eval,a w i,b w i]

theorem scale (k : ℤ) (a : Refines p q) :
    Refines (p.scaleBy k) (q.scaleBy k) := by
  intro w i
  rw [Poly.scale_eval,Poly.scale_eval,a w i]

theorem mul (a : Refines p q) (b : Refines r t) :
    Refines (p.times r) (q.times t) := by
  intro w i
  rw [Poly.times_eval,Poly.times_eval,show r.eval w = t.eval w from funext (b w),a _ i]

theorem compress (a : Refines p q) (s : Series)
    (h : (collect q).matchesTree (collect (fromSeries s)) = true) :
    Refines p (fromSeries s) := by
  intro w i
  rw [a w i,← collect_eval,Tree.matches_eq h,collect_eval]

end Refines

open KitaevCheck

theorem agreement {x : Formula} {s : Series} {M : Pin.Table}
    (hw : x.width ≤ 9) (h : Refines (expand x 0) (fromSeries s))
    (rows : every (validRow s M) 512 = true)
    (small : every (boundedRow 512 23592960000 M) 512 = true) :
    every (x.agrees 9 M) 512 = true := by
  rw [every_eq]
  intro i hi
  rw [agrees,Bool.and_eq_true,every_eq]
  constructor
  · intro j hj
    have a := every_eq.mp small i hi
    have b : (rowTotal (M i) 512 : ℝ) ≤ 23592960000 := by
      exact_mod_cast (show rowTotal (M i) 512 ≤ 23592960000 from of_decide_eq_true a)
    rw [rowTotal_eq] at b
    have c := (Finset.single_le_sum (f:=fun k => |(M i k:ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hj)).trans b
    apply decide_eq_true
    exact_mod_cast c.trans (by norm_num : (23592960000:ℝ) ≤ 2^61)
  · rw [← expand_eq x (by omega) place hi,h place i,fromSeries_eval]
    exact every_eq.mp rows i hi

end Theory.KitaevStrict.JW.Stages.Rotor.Formula.Words
