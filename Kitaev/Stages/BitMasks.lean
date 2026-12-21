import Kitaev.Stages.Words

/-!
# Signed permutations in the nine-site representation

In a product, the flip masks add by bitwise XOR. Moving a sign
past the preceding flip contributes a constant sign.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula.Words
open KitaevCheck

def parityBits : ℕ :=
  7877703466965951741784356862959128443265788382021580589009765834561689170293574700951863729220303088751879007905492507289381878411509378061636115163081110

def mix (k i : ℕ) := i ^^^ (i >>> k)
def foldBits (i : ℕ) := mix 1 (mix 2 (mix 4 (mix 8 i)))

theorem mix_xor (k x y : ℕ) : mix k (x ^^^ y) = mix k x ^^^ mix k y := by
  rw [mix,mix,mix,Nat.shiftRight_xor_distrib]
  simp only [Nat.xor_assoc]
  rw [← Nat.xor_assoc y, Nat.xor_comm y, Nat.xor_assoc]

theorem parityTable :
    every (fun i => (parityBits >>> i) % 2 == foldBits i % 2) 512 = true := by
  decide +kernel

def pm (i : ℕ) : ℤ := if i%2 = 0 then 1 else -1
def phaseBit (i : ℕ) : ℤ := pm (parityBits >>> i)

theorem pm_xor (x y : ℕ) : pm (x ^^^ y) = pm x * pm y := by
  unfold pm
  rw [Nat.xor_mod_two_eq]
  split_ifs <;> norm_num1
  all_goals omega

theorem phaseBit_xor {x y : ℕ} (hx : x < 512) (hy : y < 512) :
    phaseBit (x ^^^ y) = phaseBit x * phaseBit y := by
  have q (a : ℕ) (ha : a < 512) : phaseBit a = pm (foldBits a) := by
    have h := every_eq.mp parityTable a ha
    rw [phaseBit,pm,pm,beq_iff_eq.mp h]
  have z : x ^^^ y < 512 := Nat.xor_lt_two_pow (n:=9) hx hy
  rw [q x hx,q y hy,q _ z]
  simp only [foldBits,mix_xor,pm_xor]

def flip (k : ℕ) := (k / 512) % 512
def mask (k : ℕ) := k % 512

theorem flip_lt (k : ℕ) : flip k < 512 := Nat.mod_lt _ (by decide)
theorem mask_lt (k : ℕ) : mask k < 512 := Nat.mod_lt _ (by decide)

def key (x y : ℕ) := 512*x+y

theorem key_spec {x y : ℕ} (hx : x < 512) (hy : y < 512) :
    flip (key x y) = x ∧ mask (key x y) = y := by
  unfold flip mask key
  omega

def prodKey (k l : ℕ) := key (flip k ^^^ flip l) (mask k ^^^ mask l)

def signFactor (k l : ℕ) := phaseBit (flip k &&& mask l)

def action (k : ℕ) (w : ℕ → ℤ) (i : ℕ) :=
  phaseBit (i &&& mask k) * w (flip k ^^^ i)

theorem action_mul (k l : ℕ) (w : ℕ → ℤ) (i : ℕ) :
    action k (action l w) i = signFactor k l * action (prodKey k l) w i := by
  have a := key_spec (Nat.xor_lt_two_pow (n:=9) (flip_lt k) (flip_lt l))
    (Nat.xor_lt_two_pow (n:=9) (mask_lt k) (mask_lt l))
  have b (x y : ℕ) : x &&& mask y < 512 := Nat.and_le_right.trans_lt (mask_lt y)
  have c : (flip k ^^^ i) &&& mask l = (flip k &&& mask l) ^^^ (i &&& mask l) := by
    rw [Nat.and_comm,Nat.and_xor_distrib_left,Nat.and_comm (mask l),Nat.and_comm (mask l)]
  rw [action,action,signFactor,action,prodKey,a.1,a.2,Nat.and_xor_distrib_left,c,
    phaseBit_xor (b i k) (b i l),phaseBit_xor (b (flip k) l) (b i l),
    ← Nat.xor_assoc,Nat.xor_comm (flip l)]
  ring

theorem action_one (w : ℕ → ℤ) (i : ℕ) : action 0 w i = w i := by
  rw [action,show mask 0 = 0 by decide,show flip 0 = 0 by decide,Nat.and_zero,Nat.zero_xor,
    show phaseBit 0 = 1 by decide,one_mul]

def bKey (j : ℕ) := key (2^(8-j)) (512-2^(9-j))
def zKey (j : ℕ) := key 0 (2^(8-j))

def matching (j i : ℕ) :=
  (flip (bKey j) ^^^ i == toggle 9 j i) &&
  (phaseBit (i &&& mask (bKey j)) == phase 9 j i) &&
  (flip (zKey j) ^^^ i == i) &&
  (phaseBit (i &&& mask (zKey j)) == bit 9 j i)

theorem matches_all : every (fun j => every (matching j) 512) 9 = true := by
  decide +kernel

theorem action_generators {i j : ℕ} (hi : i < 512) (hj : j < 9) (w : ℕ → ℤ) :
    action (bKey j) w i = phase 9 j i * w (toggle 9 j i) ∧
    action (zKey j) w i = bit 9 j i * w i := by
  have a := every_eq.mp (every_eq.mp matches_all j hj) i hi
  simp only [matching,Bool.and_eq_true,beq_iff_eq] at a
  simp only [action,a.1.1.1,a.1.1.2,a.1.2,a.2,and_self]

theorem trim (k : ℕ) (w : ℕ → ℤ) (i : ℕ) :
    action (k%2^18) w i = action k w i := by
  have h : flip (k%2^18) = flip k ∧ mask (k%2^18) = mask k := by
    norm_num [flip,mask]
    all_goals omega
  rw [action,action,h.1,h.2]

theorem lowBit (x : ℕ) : x &&& 1 = x%2 := Nat.and_two_pow_sub_one_eq_mod x 1

theorem lowNine (x : ℕ) : x &&& 511 = x%512 := Nat.and_two_pow_sub_one_eq_mod x 9

def coeff (k : ℕ) : ℤ := pm (k >>> 18) * (↑(k >>> 19) : ℤ)

theorem value_eq (k i : ℕ) : value k i = coeff k * action k place i := by
  have f : (k >>> 9) &&& 511 = flip k := by rw [lowNine,Nat.shiftRight_eq_div_pow];rfl
  have g : i &&& k &&& 511 = i &&& mask k := by rw [Nat.and_assoc,lowNine];rfl
  have h (u : ℕ) (a : ℕ) :
      (if u &&& 1 == 0 then Int.ofNat a else -Int.ofNat a) = pm u*(a:ℤ) := by
    simp [pm,ite_mul]
  unfold value
  dsimp only
  rw [f,g,h,pm_xor,coeff,action,phaseBit,Nat.shiftLeft_eq_mul_pow,Int.natCast_mul,
    Int.natCast_pow,place,pow_mul]
  norm_num only [Nat.cast_ofNat]
  unfold parityBits
  ring

end Theory.KitaevStrict.JW.Stages.Rotor.Formula.Words
