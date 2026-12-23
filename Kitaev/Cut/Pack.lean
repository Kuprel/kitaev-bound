import Mathlib

/-! The kernel test of one level of the table recursion. Rows of 200 entries are packed into one number,
32 bits per entry, so a whole row is compared with one subtraction. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Pack

abbrev Code := ℕ → ℕ

noncomputable def every (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun k ih => cond (p k) ih false) n

/-- `X ≤ Y` in every slot. `HO` has bit 31 of every slot set. -/
def lane (HO X Y : ℕ) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add Y HO) X) HO) HO
def dig (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 32 i)) 4294967295

/-- `b = W4 (1 + clip u)`, `a = 14 W4 - 2 b`: the weight is `(10 a b / (a² + 25 b²))²`, here in units `1/4096`. -/
def num (a b : ℕ) : ℕ := Nat.mul 409600 (Nat.mul (Nat.mul a a) (Nat.mul b b))
def den (a b : ℕ) : ℕ := Nat.pow (Nat.add (Nat.mul a a) (Nat.mul 25 (Nat.mul b b))) 2
def lo (W4 b : ℕ) : ℕ := Nat.div (num (Nat.sub (Nat.mul 14 W4) (Nat.mul 2 b)) b) (den (Nat.sub (Nat.mul 14 W4) (Nat.mul 2 b)) b)
def hi (W4 b : ℕ) : ℕ := cond (Nat.ble 4096 (lo W4 b)) 4096 (Nat.succ (lo W4 b))
def top (W4 b : ℕ) : ℕ := cond (Nat.ble b (Nat.mul 2 W4)) b (Nat.mul 2 W4)
def bLlo (T W4 p s : ℕ) : ℕ := top W4 (Nat.sub (Nat.add W4 (Nat.mul 2 T)) (Nat.add (Nat.add (Nat.mul 4 s) 4) (Nat.sub (Nat.mul 2 T) (Nat.add (Nat.mul 2 (Nat.add p s)) 2))))
def bLhi (T W4 p s : ℕ) : ℕ := top W4 (Nat.sub (Nat.add W4 (Nat.mul 2 T)) (Nat.add (Nat.mul 4 s) (Nat.sub (Nat.mul 2 T) (Nat.add (Nat.mul 2 (Nat.add p s)) 2))))
def bRlo (T W4 p s : ℕ) : ℕ := top W4 (Nat.sub (Nat.add W4 (Nat.mul 4 p)) (Nat.add (Nat.mul 2 T) (Nat.sub (Nat.add (Nat.mul 2 (Nat.add p s)) 2) (Nat.mul 2 T))))
def bRhi (T W4 p s : ℕ) : ℕ := top W4 (Nat.sub (Nat.add W4 (Nat.add (Nat.mul 4 p) 4)) (Nat.add (Nat.mul 2 T) (Nat.sub (Nat.add (Nat.mul 2 (Nat.add p s)) 2) (Nat.mul 2 T))))

/-- `4096 (O + c) ≤ l a + (4096 - l) I` in every slot. -/
def ineq (ones HO O I a c l : ℕ) : Bool :=
  lane HO (Nat.mul 4096 (Nat.add O (Nat.mul c ones))) (Nat.add (Nat.mul (Nat.mul l a) ones) (Nat.mul (Nat.sub 4096 l) I))
def cost (a0 a1 k : ℕ) : ℕ := Nat.succ (Nat.shiftRight (Nat.add a0 (Nat.mul a1 k)) 20)
def both (ones HO : ℕ) (O : Code) (I a c l h m : ℕ) : Bool :=
  cond (Nat.ble 200 m) true (cond (ineq ones HO (O m) I a c l) (ineq ones HO (O m) I a c h) false)
/-- One pair of cells `p`,`s`: the mean lies in the cell `(p+s)/2` or `(p+s+1)/2`. -/
def cellpair (ones HO : ℕ) (O : Code) (I a c l h p s : ℕ) : Bool :=
  cond (both ones HO O I a c l h (Nat.div (Nat.add p s) 2))
    (cond (Nat.beq (Nat.mod (Nat.add p s) 2) 0) true (both ones HO O I a c l h (Nat.succ (Nat.div (Nat.add p s) 2)))) false

/-- Right decision: `VC` columns of the table, `WC` columns of the intermediate table. -/
def right (ones HO T W4 a0 a1 : ℕ) (VC WC : Code) (p s : ℕ) : Bool :=
  cellpair ones HO WC (VC p) (dig (VC s) p) (cost a0 a1 (Nat.add (Nat.mul 4 p) s)) (lo W4 (bRlo T W4 p s)) (hi W4 (bRhi T W4 p s)) p s
/-- Left decision: `WR` rows of the intermediate table, `VR'` rows of the next table. -/
def left (ones HO T W4 a0 a1 : ℕ) (VC WR VR' : Code) (p s : ℕ) : Bool :=
  cellpair ones HO VR' (WR s) (dig (VC s) p) (cost a0 a1 (Nat.add (Nat.mul 4 s) p)) (lo W4 (bLlo T W4 p s)) (hi W4 (bLhi T W4 p s)) p s
/-- All 200 entries are below `2^17` and nothing is left above them. -/
def small (mask x : ℕ) : Bool := Nat.beq (Nat.land x mask) x
def turn (R C : Code) (p s : ℕ) : Bool := Nat.beq (dig (R p) s) (dig (C s) p)

end Theory.KitaevCut.Pack
