import Kitaev.Cut.Noise
import Kitaev.Cut.Bottom

/-! The soft ends of the noise certificate as terms. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Cert
open Finset Block Window

/-- `t` on all but the first `j` sites. -/
def lP (j : ℕ) : Tm → Tm
  | .pl c cb D u a A f s o => .pl (fun α => c (Nat.div α (Nat.pow 2 j))) cb D u a A (fun α => f (Nat.div α (Nat.pow 2 j))) (Nat.mul (Nat.pow 2 j) s)
      (fun α => Nat.add (Nat.mod α (Nat.pow 2 j)) (Nat.mul (Nat.pow 2 j) (o (Nat.div α (Nat.pow 2 j)))))
  | t => t

theorem lP_sem (j w : ℕ) (c : ℕ → ℤ) (cb D u a : ℕ) (A : Code) (f : ℕ → ℕ) (s : ℕ) (o : ℕ → ℕ) (α β : ℕ) :
    (lP j (.pl c cb D u a A f s o)).sem w α β = if α%2^j = β%2^j then (Tm.pl c cb D u a A f s o).sem w (α/2^j) (β/2^j) else 0 := by
  have p : 0 < 2^j := by positivity
  show c (α/2^j) * (∑ q ∈ range D, if β = α%2^j + 2^j*o (α/2^j) + 2^j*s*q then en u a (A (f (α/2^j))) q else 0) =
    if α%2^j = β%2^j then c (α/2^j) * (∑ q ∈ range D, if β/2^j = o (α/2^j) + s*q then en u a (A (f (α/2^j))) q else 0) else 0
  have h : ∀ q, (β = α%2^j + 2^j*o (α/2^j) + 2^j*s*q) ↔ α%2^j = β%2^j ∧ β/2^j = o (α/2^j) + s*q := by
    intro q
    rw [show α%2^j + 2^j*o (α/2^j) + 2^j*s*q = α%2^j + 2^j*(o (α/2^j)+s*q) by ring]
    constructor
    · intro e
      have l := Nat.mod_lt α p
      constructor
      · rw [e, Nat.add_mul_mod_self_left, Nat.mod_mod]
      · rw [e, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt l, zero_add]
    · rintro ⟨e1, e2⟩; rw [e1, ← e2]; exact (Nat.mod_add_div _ _).symm
  split_ifs with e
  · congr 1; exact sum_congr rfl fun q _ => if_congr (by rw [h]; tauto) rfl rfl
  · rw [sum_eq_zero fun q _ => if_neg fun H => e ((h q).1 H).1, mul_zero]

variable {w u sP B : ℕ} {A : Code}

theorem l_id (j N : ℕ) (c : ℤ) {x y : ℕ} (hx : x < 2^j*N) (hy : y < 2^j*N) :
    ((lP j (th c N u sP A)).sem w x y : ℝ) = c * 2^B * lfts j (mk u sP B A) x y := by
  have e : ∀ z, z < 2^j*N → z/2^j < N := fun z hz => by rwa [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
  rw [th, lP_sem, lfts]
  split_ifs
  · exact id_sem u sP B A (e x hx) (e y hy) c
  · simp

theorem l_LJ (j l : ℕ) (c : ℤ) {x y : ℕ} (hx : x < 2^j*2^(l+2)) :
    ((lP j (tj c l u sP A)).sem w x y : ℝ) = c * 2^B * lfts j (LJ l (mk u sP B A)) x y := by
  have e : x/2^j < 2^(l+2) := by rwa [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
  rw [tj, lP_sem, lfts]
  split_ifs
  · exact LJ_sem u sP B A l e c
  · simp

theorem l_L2 (j l : ℕ) {uΛ sΛ : ℕ} {Λ : Code} (hY : ∀ i < 2^l, ∀ j < 2^l, iM u sP A i j = ∑ z ∈ range (2^l), iM uΛ sΛ Λ z i * iM uΛ sΛ Λ z j)
    (c : ℤ) {x y : ℕ} (hx : x < 2^j*2^(l+2)) (hy : y < 2^j*2^(l+2)) :
    ((lP j (th c (2^l) u sP A)).sem w x y : ℝ) = c * (2^B*2^B) * lfts j (L2 l (mk uΛ sΛ B Λ)) x y := by
  have e : ∀ z, z < 2^j*2^(l+2) → z/2^j < 2^(l+2) := fun z hz => by rwa [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
  rw [th, lP_sem, lfts]
  split_ifs
  · exact L2_sem (B := B) l hY (e x hx) (e y hy) c
  · simp

/-! The left end: sites `0,…,3`, flips by `kp`. -/

/-- What the flips leave unchanged. -/
def inv (x : ℕ) : ℕ := x%2 + 2*((x/2+x/4+x/8)%2)
def kq (t : ℕ) : ℕ := 4*t + 2*((t/2+t)%2)

set_option maxRecDepth 100000 in
theorem fl1 : ∀ x < 16, ∀ y < 16, ∀ t < 4, (y = x ^^^ (kp t <<< 1) ↔ inv x = inv y ∧ t = x/4 ^^^ y/4) := by decide +kernel
set_option maxRecDepth 100000 in
theorem fl2 : ∀ x < 64, ∀ y < 64, ∀ q < 4, (y = Nat.xor x (kq (Nat.xor q (x/4%4))) ↔ (x/16 = y/16 ∧ inv (x%16) = inv (y%16)) ∧ q = y%16/4) := by decide +kernel
theorem xl : ∀ x < 16, ∀ y < 16, x/4 ^^^ (x/4 ^^^ y/4) = y/4 ∧ x/4 ^^^ y/4 < 4 := by decide +kernel

theorem Lw_eq (Λ : Mat) {x y : ℕ} (hx : x < 16) (hy : y < 16) : Lw Λ x y = if inv x = inv y then Λ (x/4) (y/4) else 0 := by
  obtain ⟨e, l⟩ := xl x hx y hy
  rw [Lw, sum_congr rfl fun t ht => if_congr (fl1 x hx y hy t (mem_range.1 ht)) rfl rfl]
  by_cases c : inv x = inv y
  · rw [if_pos c, sum_eq_single (x/4 ^^^ y/4), if_pos ⟨c, rfl⟩, e]
    · intro t _ ht; rw [if_neg fun H => ht H.2]
    · intro hn; exact absurd (mem_range.2 l) hn
  · rw [if_neg c]; exact sum_eq_zero fun t _ => if_neg fun H => c H.1

theorem inv_sum (f : ℕ → ℝ) {v : ℕ} (hv : v < 4) : ∑ z ∈ range (2^4), (if inv z = v then f (z/4) else 0) = ∑ q ∈ range 4, f q := by
  have i4 : inv 0 = 0 ∧ inv 1 = 1 ∧ inv 2 = 2 ∧ inv 3 = 3 ∧ inv 4 = 2 ∧ inv 5 = 3 ∧ inv 6 = 0 ∧ inv 7 = 1 ∧ inv 8 = 2 ∧ inv 9 = 3 ∧ inv 10 = 0 ∧
    inv 11 = 1 ∧ inv 12 = 0 ∧ inv 13 = 1 ∧ inv 14 = 2 ∧ inv 15 = 3 := by decide
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := i4
  rw [show 2^4 = 16 by norm_num]
  simp only [sum_range_succ, sum_range_zero, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
  interval_cases v <;> norm_num

theorem inv_lt (x : ℕ) : inv x < 4 := by unfold inv; omega

theorem LwLw (Λ : Mat) {x y : ℕ} (hx : x < 16) (hy : y < 16) : ∑ z ∈ range (2^4), Lw Λ z x * Lw Λ z y =
    if inv x = inv y then ∑ q ∈ range 4, Λ q (x/4) * Λ q (y/4) else 0 := by
  rw [sum_congr rfl fun z hz => by rw [Lw_eq Λ (show z < 16 by simpa using hz) hx, Lw_eq Λ (show z < 16 by simpa using hz) hy]]
  by_cases c : inv x = inv y
  · rw [if_pos c, ← inv_sum (fun q => Λ q (x/4) * Λ q (y/4)) (inv_lt x)]
    refine sum_congr rfl fun z _ => ?_
    by_cases c1 : inv z = inv x
    · rw [if_pos c1, if_pos (c1.trans c), if_pos c1]
    · rw [if_neg c1, if_neg c1, zero_mul]
  · rw [if_neg c]
    refine sum_eq_zero fun z _ => ?_
    by_cases c1 : inv z = inv x
    · rw [if_neg fun H => c (c1.symm.trans H), mul_zero]
    · rw [if_neg c1, zero_mul]

/-- The operator at the left end, `c` with or without the sign of the first site. -/
def lwT (c : ℕ → ℤ) (cb u a : ℕ) (A : Code) : Tm :=
  .pg c cb 4 u a A (fun α => Nat.mod (Nat.div α 4) 4) (fun q α => Nat.xor α (kq (Nat.xor q (Nat.mod (Nat.div α 4) 4))))

theorem lw_sem (c : ℕ → ℤ) (cb : ℕ) {x y : ℕ} (hx : x < 64) (hy : y < 64) :
    ((lwT c cb u sP A).sem w x y : ℝ) = c x * 2^B * if x/16 = y/16 ∧ inv (x%16) = inv (y%16) then mk u sP B A (x%16/4) (y%16/4) else 0 := by
  have e : (lwT c cb u sP A).sem w x y = c x * if x/16 = y/16 ∧ inv (x%16) = inv (y%16) then en u sP (A (x/4%4)) (y%16/4) else 0 := by
    show c x * (∑ q ∈ range 4, if y = Nat.xor x (kq (Nat.xor q (x/4%4))) then en u sP (A (x/4%4)) q else 0) = _
    rw [pl_sum (r := y%16/4) (P := x/16 = y/16 ∧ inv (x%16) = inv (y%16)) (fun q => Nat.xor x (kq (Nat.xor q (x/4%4)))) _ (fun _ => by omega)
      fun q hq => fl2 x hx y hy q hq]
  rw [e, show x%16/4 = x/4%4 by omega]
  push_cast
  split_ifs
  · rw [en_real u sP B A]; ring
  · ring

theorem lw1_sem (c : ℤ) {x y : ℕ} (hx : x < 64) (hy : y < 64) :
    ((lwT (fun x => Int.mul c (sg x 0)) (Int.natAbs c) u sP A).sem w x y : ℝ) = c * 2^B * rgt 4 (fun x y => sgnb x 0 * Lw (mk u sP B A) x y) x y := by
  have s : sgnb x 0 = sgnb (x%16) 0 := by
    rw [sgnb, sgnb, show (16:ℕ) = 2^4 by norm_num, Nat.testBit_mod_two_pow]; simp
  rw [lw_sem (B := B) _ _ hx hy, rgt, show (2:ℕ)^4 = 16 by norm_num, Lw_eq _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)),
    show ((Int.mul c (sg x 0) : ℤ):ℝ) = c * sg x 0 from Int.cast_mul _ _, sg_eq, ← s]
  by_cases c1 : x/16 = y/16
  · by_cases c2 : inv (x%16) = inv (y%16)
    · rw [if_pos ⟨c1, c2⟩, if_pos c1, if_pos c2]; ring
    · rw [if_neg fun H => c2 H.2, if_pos c1, if_neg c2]; ring
  · rw [if_neg fun H => c1 H.1, if_neg c1]; ring

theorem lw2_sem {uY sY : ℕ} {Y : Code} (hY : ∀ i < 4, ∀ j < 4, iM uY sY Y i j = ∑ z ∈ range 4, iM u sP A z i * iM u sP A z j)
    (c : ℤ) {x y : ℕ} (hx : x < 64) (hy : y < 64) :
    ((lwT (fun _ => c) (Int.natAbs c) uY sY Y).sem w x y : ℝ) =
      c * (2^B*2^B) * rgt 4 (fun x y => ∑ z ∈ range (2^4), Lw (mk u sP B A) z x * Lw (mk u sP B A) z y) x y := by
  rw [lw_sem (B := B) _ _ hx hy, rgt, show (2:ℕ)^4 = 16 by norm_num]
  have l := LwLw (mk u sP B A) (x := x%16) (y := y%16) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  rw [show (2:ℕ)^4 = 16 by norm_num] at l
  rw [l]
  by_cases c1 : x/16 = y/16
  · by_cases c2 : inv (x%16) = inv (y%16)
    · have e : (2:ℝ)^B * mk uY sY B Y (x%16/4) (y%16/4) = (2^B*2^B) * ∑ q ∈ range 4, mk u sP B A q (x%16/4) * mk u sP B A q (y%16/4) := by
        have := congrArg (Int.cast : ℤ → ℝ) (hY (x%16/4) (by omega) (y%16/4) (by omega))
        push_cast at this
        simp only [mk, mul_sum]
        rw [mul_div_cancel₀ _ (by positivity), this]
        exact sum_congr rfl fun q _ => by field_simp
      rw [if_pos ⟨c1, c2⟩, if_pos c1, if_pos c2, mul_assoc, e]; ring
    · rw [if_neg fun H => c2 H.2, if_pos c1, if_neg c2]; ring
  · rw [if_neg fun H => c1 H.1, if_neg c1]; ring

end Theory.KitaevCut.Cert
