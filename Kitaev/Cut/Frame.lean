import Kitaev.Cut.Ham

/-! Compressed matrices on words. A family `V k i` of vectors on words with `nb+k` sites is closed
under appending a site on either side. Matrices built from it turn the inequalities of `sweep`
into inequalities between small matrices. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

structure Fam (d nb : ℕ) where
  V : ℕ → ℕ → ℕ → ℝ
  R : ℕ → ℕ → ℕ → ℝ
  L : ℕ → ℕ → ℕ → ℝ
  hR : ∀ k, ∀ i < d, ∀ w < 2^(nb+k), ∀ t < 2, V (k+1) i (w+2^(nb+k)*t) = ∑ o ∈ range d, R i t o * V k o w
  hL : ∀ k, ∀ i < d, ∀ w < 2^(nb+k), ∀ s < 2, V (k+1) i (s+2*w) = ∑ o ∈ range d, L i s o * V k o w

/-- Positive on real vectors with `m` entries. -/
def Pos (m : ℕ) (T : Mat) : Prop := ∀ f : ℕ → ℝ, 0 ≤ ∑ i ∈ range m, ∑ j ∈ range m, T i j * (f i * f j)

theorem Psd_congr {w : ℕ} {M M' : Mat} (h : ∀ x < 2^w, ∀ y < 2^w, M' x y = M x y) (p : Psd w M) : Psd w M' := fun f =>
  (p f).trans (le_of_eq (sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [h x (mem_range.1 hx) y (mem_range.1 hy)]))

/-- The matrix `T` read through indices `a x i` and vectors `v i`. -/
def rd (d : ℕ) (T : Mat) (a : ℕ → ℕ → ℕ) (v : ℕ → ℕ → ℝ) : Mat := fun x y =>
  ∑ i ∈ range d, ∑ j ∈ range d, T (a x i) (a y j) * (v i x * v j y)

theorem rd_psd {d D w : ℕ} {T : Mat} {a : ℕ → ℕ → ℕ} {v : ℕ → ℕ → ℝ} (ha : ∀ x < 2^w, ∀ i < d, a x i < D)
    (h : Pos D T) : Psd w (rd d T a v) := by
  refine Psd_congr (fun x hx y hy => ?_) (Psd_comp (w := w) (fun α x => ∑ i ∈ range d, if a x i = α then v i x else 0) h)
  have e : ∀ x < 2^w, ∀ c : ℕ → ℝ, ∑ α ∈ range D, c α * ∑ i ∈ range d, (if a x i = α then v i x else 0) =
      ∑ i ∈ range d, c (a x i) * v i x := by
    intro x hx c
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single (a x i)]
    · rw [if_pos rfl]
    · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
    · intro hn; exact absurd (mem_range.2 (ha x hx i (mem_range.1 hi))) hn
  have e1 : ∀ α, ∑ β ∈ range D, T α β * ((∑ i ∈ range d, if a x i = α then v i x else 0) *
      ∑ j ∈ range d, if a y j = β then v j y else 0) =
      (∑ j ∈ range d, T α (a y j) * v j y) * ∑ i ∈ range d, if a x i = α then v i x else 0 := by
    intro α
    rw [← e y hy, sum_mul]; exact sum_congr rfl fun β _ => by ring
  rw [sum_congr rfl fun α _ => e1 α, e x hx fun α => ∑ j ∈ range d, T α (a y j) * v j y, rd]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]; exact sum_congr rfl fun j _ => by ring

namespace Fam
variable {d nb : ℕ} (F : Fam d nb)

/-- First site free, the family on the rest. -/
def PL (A : Mat) (k : ℕ) : Mat := rd d A (fun x i => x%2*d+i) (fun i x => F.V k i (x/2))
/-- Last site free. -/
def QR (A : Mat) (k : ℕ) : Mat := rd d A (fun x i => 2*i+x/2^(nb+k)) (fun i x => F.V k i (x%2^(nb+k)))
/-- The family on all sites. -/
def CF (A : Mat) (k : ℕ) : Mat := rd d A (fun _ i => i) (fun i x => F.V k i x)
/-- Both end sites free. -/
def LV (T : Mat) (k : ℕ) : Mat := rd d T (fun x i => x%2*(2*d)+(2*i+x/2/2^(nb+k))) (fun i x => F.V k i (x/2%2^(nb+k)))

/-- Contractions with the maps. Index `s (2d) + 2 o + t`. -/
def cR (A : Mat) : Mat := fun α β => ∑ i ∈ range d, ∑ j ∈ range d,
  A (α/(2*d)*d+i) (β/(2*d)*d+j) * (F.R i (α%2) (α%(2*d)/2) * F.R j (β%2) (β%(2*d)/2))
def cL (A : Mat) : Mat := fun α β => ∑ i ∈ range d, ∑ j ∈ range d,
  A (2*i+α%2) (2*j+β%2) * (F.L i (α/(2*d)) (α%(2*d)/2) * F.L j (β/(2*d)) (β%(2*d)/2))
def oR (d : ℕ) (A : Mat) : Mat := fun α β => if α%2 = β%2 then A (α/(2*d)*d+α%(2*d)/2) (β/(2*d)*d+β%(2*d)/2) else 0
def oL (d : ℕ) (A : Mat) : Mat := fun α β => if α/(2*d) = β/(2*d) then A (α%(2*d)) (β%(2*d)) else 0
/-- The same with one free site: index `2 o + t` or `s d + o`. -/
def eR (A : Mat) : Mat := fun α β => ∑ i ∈ range d, ∑ j ∈ range d, A i j * (F.R i (α%2) (α/2) * F.R j (β%2) (β/2))
def eL (A : Mat) : Mat := fun α β => ∑ i ∈ range d, ∑ j ∈ range d, A i j * (F.L i (α/d) (α%d) * F.L j (β/d) (β%d))
def pR (A : Mat) : Mat := fun α β => if α%2 = β%2 then A (α/2) (β/2) else 0
def pL (d : ℕ) (A : Mat) : Mat := fun α β => if α/d = β/d then A (α%d) (β%d) else 0

theorem dec {s i t : ℕ} (hi : i < d) (ht : t < 2) :
    (s*(2*d)+(2*i+t))/(2*d) = s ∧ (s*(2*d)+(2*i+t))%(2*d) = 2*i+t ∧ (s*(2*d)+(2*i+t))%2 = t := by
  have h : 2*i+t < 2*d := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  · rw [show s*(2*d)+(2*i+t) = t+2*(s*d+i) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem pair (i : ℕ) {t : ℕ} (ht : t < 2) : (2*i+t)/2 = i ∧ (2*i+t)%2 = t := by omega

theorem parts {w x : ℕ} (hx : x < 2^(w+2)) : x/2/2^w < 2 ∧ x/2 = x/2%2^w + 2^w*(x/2/2^w) ∧ x/2%2^w < 2^w ∧
    x%2^(w+1) = x%2+2*(x/2%2^w) ∧ x/2^(w+1) = x/2/2^w := by
  have p : 0 < 2^w := by positivity
  refine ⟨?_, ?_, Nat.mod_lt _ p, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc x < 2^(w+2) := hx
      _ = 2*(2*2^w) := by rw [pow_add]; ring
  · exact (Nat.mod_add_div _ _).symm
  · rw [show 2^(w+1) = 2*2^w by rw [pow_succ]; ring, Nat.mod_mul]
  · rw [show 2^(w+1) = 2*2^w by rw [pow_succ]; ring, Nat.div_div_eq_div_mul]

/-- Two linear combinations multiplied and collected. -/
theorem collect (A : Mat) (a b : ℕ → ℕ) (p q : ℕ → ℕ → ℝ) (v v' : ℕ → ℝ) :
    ∑ i ∈ range d, ∑ j ∈ range d, A (a i) (b j) * ((∑ o ∈ range d, p i o * v o) * ∑ o ∈ range d, q j o * v' o) =
    ∑ o ∈ range d, ∑ o' ∈ range d, (∑ i ∈ range d, ∑ j ∈ range d, A (a i) (b j) * (p i o * q j o')) * (v o * v' o') := by
  have e : ∀ i j, A (a i) (b j) * ((∑ o ∈ range d, p i o * v o) * ∑ o ∈ range d, q j o * v' o) =
      ∑ o ∈ range d, ∑ o' ∈ range d, A (a i) (b j) * (p i o * q j o') * (v o * v' o') := by
    intro i j
    rw [sum_mul_sum, mul_sum]; refine sum_congr rfl fun o _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun o' _ => by ring
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j]
  simp only [sum_mul]
  calc _ = ∑ i ∈ range d, ∑ o ∈ range d, ∑ j ∈ range d, ∑ o' ∈ range d, A (a i) (b j) * (p i o * q j o') * (v o * v' o') :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ o ∈ range d, ∑ i ∈ range d, ∑ j ∈ range d, ∑ o' ∈ range d, A (a i) (b j) * (p i o * q j o') * (v o * v' o') := sum_comm
    _ = ∑ o ∈ range d, ∑ i ∈ range d, ∑ o' ∈ range d, ∑ j ∈ range d, A (a i) (b j) * (p i o * q j o') * (v o * v' o') :=
        sum_congr rfl fun o _ => sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_congr rfl fun o _ => sum_comm

variable {k x y : ℕ} (A : Mat)

theorem rgt_PL (hx : x < 2^(nb+k+2)) (hy : y < 2^(nb+k+2)) : rgt (nb+k+1) (F.PL A k) x y = F.LV (oR d A) k x y := by
  obtain ⟨tx, ex, wx, mx, dx⟩ := parts hx
  obtain ⟨ty, ey, wy, my, dy⟩ := parts hy
  have m2 : ∀ z, (z%2+2*(z/2%2^(nb+k)))%2 = z%2 ∧ (z%2+2*(z/2%2^(nb+k)))/2 = z/2%2^(nb+k) := fun z => by omega
  rw [rgt, dx, dy, mx, my, LV, rd]
  split_ifs with h
  · rw [PL, rd]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    obtain ⟨a1, a2, a3⟩ := dec (s := x%2) (mem_range.1 hi) tx
    obtain ⟨b1, b2, b3⟩ := dec (s := y%2) (mem_range.1 hj) ty
    rw [oR, a1, a2, a3, b1, b2, b3, if_pos h, (m2 x).1, (m2 x).2, (m2 y).1, (m2 y).2,
      (pair i tx).1, (pair j ty).1]
  · symm
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [oR, (dec (s := x%2) (mem_range.1 hi) tx).2.2, (dec (s := y%2) (mem_range.1 hj) ty).2.2, if_neg h, zero_mul]

theorem lft_QR (hx : x < 2^(nb+k+2)) (hy : y < 2^(nb+k+2)) : lft (F.QR A k) x y = F.LV (oL d A) k x y := by
  obtain ⟨tx, -, -, -, -⟩ := parts hx
  obtain ⟨ty, -, -, -, -⟩ := parts hy
  rw [lft, LV, rd]
  split_ifs with h
  · rw [QR, rd]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    obtain ⟨a1, a2, -⟩ := dec (s := x%2) (mem_range.1 hi) tx
    obtain ⟨b1, b2, -⟩ := dec (s := y%2) (mem_range.1 hj) ty
    rw [oL, a1, a2, b1, b2, if_pos h]
  · symm
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [oL, (dec (s := x%2) (mem_range.1 hi) tx).1, (dec (s := y%2) (mem_range.1 hj) ty).1, if_neg h, zero_mul]

theorem PL_succ (hx : x < 2^(nb+k+2)) (hy : y < 2^(nb+k+2)) : F.PL A (k+1) x y = F.LV (F.cR A) k x y := by
  obtain ⟨tx, ex, wx, -, -⟩ := parts hx
  obtain ⟨ty, ey, wy, -, -⟩ := parts hy
  have vx : ∀ i ∈ range d, F.V (k+1) i (x/2) = ∑ o ∈ range d, F.R i (x/2/2^(nb+k)) o * F.V k o (x/2%2^(nb+k)) := fun i hi => by
    conv_lhs => rw [ex]
    exact F.hR k i (mem_range.1 hi) _ wx _ tx
  have vy : ∀ i ∈ range d, F.V (k+1) i (y/2) = ∑ o ∈ range d, F.R i (y/2/2^(nb+k)) o * F.V k o (y/2%2^(nb+k)) := fun i hi => by
    conv_lhs => rw [ey]
    exact F.hR k i (mem_range.1 hi) _ wy _ ty
  rw [PL, rd, sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [vx i hi, vy j hj], collect A, LV, rd]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  obtain ⟨a1, a2, a3⟩ := dec (s := x%2) (mem_range.1 hi) tx
  obtain ⟨b1, b2, b3⟩ := dec (s := y%2) (mem_range.1 hj) ty
  rw [cR, a1, a2, a3, b1, b2, b3, (pair i tx).1, (pair j ty).1]

theorem QR_succ (hx : x < 2^(nb+k+2)) (hy : y < 2^(nb+k+2)) : F.QR A (k+1) x y = F.LV (F.cL A) k x y := by
  obtain ⟨tx, -, wx, mx, dx⟩ := parts hx
  obtain ⟨ty, -, wy, my, dy⟩ := parts hy
  have vx : ∀ i ∈ range d, F.V (k+1) i (x%2^(nb+(k+1))) = ∑ o ∈ range d, F.L i (x%2) o * F.V k o (x/2%2^(nb+k)) := fun i hi => by
    rw [← add_assoc, mx]; exact F.hL k i (mem_range.1 hi) _ wx _ (Nat.mod_lt _ (by norm_num))
  have vy : ∀ i ∈ range d, F.V (k+1) i (y%2^(nb+(k+1))) = ∑ o ∈ range d, F.L i (y%2) o * F.V k o (y/2%2^(nb+k)) := fun i hi => by
    rw [← add_assoc, my]; exact F.hL k i (mem_range.1 hi) _ wy _ (Nat.mod_lt _ (by norm_num))
  rw [QR, rd, sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [vx i hi, vy j hj], ← add_assoc, dx, dy, collect A, LV, rd]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  obtain ⟨a1, a2, a3⟩ := dec (s := x%2) (mem_range.1 hi) tx
  obtain ⟨b1, b2, b3⟩ := dec (s := y%2) (mem_range.1 hj) ty
  rw [cL, a1, a2, a3, b1, b2, b3, (pair i tx).1, (pair j ty).1]

/-- A level inequality from its small matrix. -/
theorem level_psd {T : Mat} (h : Pos (4*d) T) : Psd (nb+k+2) (F.LV T k) := by
  refine rd_psd (D := 4*d) (fun x hx i hi => ?_) h
  have t := (parts hx).1
  have s : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases s with s | s <;> rw [s] <;> omega

/-! One free site. -/

theorem rgt_CF (hx : x < 2^(nb+k+1)) (hy : y < 2^(nb+k+1)) : rgt (nb+k) (F.CF A k) x y = F.QR (pR A) k x y := by
  have t : ∀ z < 2^(nb+k+1), z/2^(nb+k) < 2 := fun z hz => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hz
  have tx := t x hx
  have ty := t y hy
  rw [rgt, QR, rd]
  split_ifs with h
  · rw [CF, rd]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [pR, if_pos (by rw [(pair i tx).2, (pair j ty).2, h]), (pair i tx).1, (pair j ty).1]
  · symm
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rw [pR, if_neg (by rwa [(pair i tx).2, (pair j ty).2]), zero_mul]

theorem CF_succ_R (hx : x < 2^(nb+k+1)) (hy : y < 2^(nb+k+1)) : F.CF A (k+1) x y = F.QR (F.eR A) k x y := by
  have t : ∀ z < 2^(nb+k+1), z/2^(nb+k) < 2 := fun z hz => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hz
  have tx := t x hx
  have ty := t y hy
  have v : ∀ z < 2^(nb+k+1), ∀ i ∈ range d, F.V (k+1) i z = ∑ o ∈ range d, F.R i (z/2^(nb+k)) o * F.V k o (z%2^(nb+k)) := by
    intro z hz i hi
    conv_lhs => rw [(Nat.mod_add_div z (2^(nb+k))).symm]
    exact F.hR k i (mem_range.1 hi) _ (Nat.mod_lt _ (by positivity)) _ (t z hz)
  rw [CF, rd, sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [v x hx i hi, v y hy j hj], collect A (fun i => i) (fun i => i), QR, rd]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [eR, (pair i tx).1, (pair j ty).1,
    (pair i tx).2, (pair j ty).2]

theorem decL {s i : ℕ} (hi : i < d) : (s*d+i)/d = s ∧ (s*d+i)%d = i := by
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem lft_CF : lft (F.CF A k) x y = F.PL (pL d A) k x y := by
  rw [lft, PL, rd]
  split_ifs with h
  · rw [CF, rd]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [pL, (decL (mem_range.1 hi)).1, (decL (mem_range.1 hi)).2, (decL (mem_range.1 hj)).1, (decL (mem_range.1 hj)).2, if_pos h]
  · symm
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [pL, (decL (mem_range.1 hi)).1, (decL (mem_range.1 hj)).1, if_neg h, zero_mul]

theorem CF_succ_L (hx : x < 2^(nb+k+1)) (hy : y < 2^(nb+k+1)) : F.CF A (k+1) x y = F.PL (F.eL A) k x y := by
  have v : ∀ z < 2^(nb+k+1), ∀ i ∈ range d, F.V (k+1) i z = ∑ o ∈ range d, F.L i (z%2) o * F.V k o (z/2) := by
    intro z hz i hi
    conv_lhs => rw [(Nat.mod_add_div z 2).symm]
    exact F.hL k i (mem_range.1 hi) _ (by rw [pow_succ] at hz; omega) _ (Nat.mod_lt _ (by norm_num))
  rw [CF, rd, sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [v x hx i hi, v y hy j hj], collect A (fun i => i) (fun i => i), PL, rd]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [eL, (decL (mem_range.1 hi)).1, (decL (mem_range.1 hi)).2, (decL (mem_range.1 hj)).1, (decL (mem_range.1 hj)).2]

theorem QR_psd {T : Mat} (h : Pos (2*d) T) : Psd (nb+k+1) (F.QR T k) :=
  rd_psd (D := 2*d) (fun x hx i hi => by
    have : x/2^(nb+k) < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hx
    omega) h

theorem PL_psd {T : Mat} (h : Pos (2*d) T) : Psd (nb+k+1) (F.PL T k) :=
  rd_psd (D := 2*d) (fun x _ i hi => by
    have s : x%2 = 0 ∨ x%2 = 1 := by omega
    rcases s with s | s <;> rw [s] <;> omega) h

end Fam
end
end Theory.KitaevCut.Window
