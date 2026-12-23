import Kitaev.Cut.Comp
import Kitaev.Cut.Cert

/-! From stored integers to the small matrices. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Cert
open Finset Block Window

/-- The integers of a code. -/
def iM (u s : ℕ) (A : Code) : ℕ → ℕ → ℤ := fun i j => en u s (A i) j
/-- The matrix with denominators `2^B`. -/
noncomputable def mk (u s B : ℕ) (A : Code) : Mat := fun i j => (iM u s A i j : ℝ)/2^B

/-- `A` on all but the last index digit in base 2: `α ↦ α/2`. -/
def tl (c : ℤ) (D u a : ℕ) (A : Code) : Tm :=
  .pl (fun _ => c) (Int.natAbs c) D u a A (fun α => Nat.div α 2) 2 (fun α => Nat.mod α 2)
/-- `A` on the index modulo `N`. -/
def th (c : ℤ) (N u a : ℕ) (A : Code) : Tm :=
  .pl (fun _ => c) (Int.natAbs c) N u a A (fun α => Nat.mod α N) 1 (fun α => Nat.mul N (Nat.div α N))

/-- Entries do not depend on the width once the digits fit. -/
theorem pl_sum {D β r : ℕ} {P : Prop} [Decidable P] (pos : ℕ → ℕ) (g : ℕ → ℤ) (hr : P → r < D)
    (h : ∀ q < D, (β = pos q ↔ P ∧ q = r)) : (∑ q ∈ range D, if β = pos q then g q else 0) = if P then g r else 0 := by
  by_cases p : P
  · rw [if_pos p, sum_eq_single r]
    · rw [if_pos ((h r (hr p)).2 ⟨p, rfl⟩)]
    · intro q hq hne; rw [if_neg fun e => hne ((h q (mem_range.1 hq)).1 e).2]
    · intro hn; exact absurd (mem_range.2 (hr p)) hn
  · rw [if_neg p]
    exact sum_eq_zero fun q hq => if_neg fun e => p ((h q (mem_range.1 hq)).1 e).1

theorem tl_sem {w u a D α β : ℕ} {c : ℤ} {A : Code} (hβ : β < 2*D) :
    (tl c D u a A).sem w α β = c * if α%2 = β%2 then en u a (A (α/2)) (β/2) else 0 := by
  show c * (∑ q ∈ range D, if β = α%2+2*q then en u a (A (α/2)) q else 0) = _
  rw [pl_sum (r := β/2) (P := α%2 = β%2) (fun q => α%2+2*q) _ (fun _ => by omega) fun q _ => by omega]

theorem th_sem {w u a N α β : ℕ} {c : ℤ} {A : Code} (hN : 0 < N) :
    (th c N u a A).sem w α β = c * if α/N = β/N then en u a (A (α%N)) (β%N) else 0 := by
  show c * (∑ q ∈ range N, if β = N*(α/N)+1*q then en u a (A (α%N)) q else 0) = _
  rw [pl_sum (r := β%N) (P := α/N = β/N) (fun q => N*(α/N)+1*q) _ (fun _ => Nat.mod_lt _ hN) fun q hq => by
    rw [one_mul, add_comm]
    constructor
    · intro e
      have e1 : β/N = α/N := by rw [e, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hq, zero_add]
      have e2 : β%N = q := by rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
      exact ⟨e1.symm, e2.symm⟩
    · rintro ⟨h, rfl⟩; rw [h]; exact (Nat.mod_add_div _ _).symm]

theorem dg_sem {w cb α β : ℕ} {c : ℕ → ℤ} {σ : ℕ → ℕ} : (Tm.dg c cb σ).sem w α β = c α * if β = σ α then 1 else 0 := rfl

theorem cj_sem {w D u a j α β : ℕ} {c : ℤ} {A J : Code} : (Tm.cj c D u a A j J).sem w α β =
    c * ∑ p ∈ range D, ∑ q ∈ range D, en u a (A p) q * (en w j (J p) α * en w j (J q) β) := by
  show c * ∑ p ∈ range D, en w j (J p) α * ∑ q ∈ range D, en u a (A p) q * en w j (J q) β = _
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun q _ => by ring

/-- Rows `s d + i` that see only the arguments with `σ x = s`. -/
theorem group_high {d x y : ℕ} (hd : 0 < d) (A J : ℕ → ℕ → ℤ) (W : ℕ → ℕ → ℤ) (σ : ℕ → ℕ) (hx : σ x < 2) (hy : σ y < 2)
    (h : ∀ z, z = x ∨ z = y → ∀ p < 2*d, J p z = if σ z = p/d then W (p%d) z else 0) :
    ∑ p ∈ range (2*d), ∑ q ∈ range (2*d), A p q * (J p x * J q y) =
      ∑ i ∈ range d, ∑ j ∈ range d, A (σ x*d+i) (σ y*d+j) * (W i x * W j y) := by
  have one : ∀ z, z = x ∨ z = y → σ z < 2 → ∀ f : ℕ → ℤ, ∑ p ∈ range (2*d), f p * J p z = ∑ i ∈ range d, f (σ z*d+i) * W i z := by
    intro z hz hs f
    have e : ∀ b < 2, ∀ i < d, f (b*d+i) * J (b*d+i) z = if σ z = b then f (b*d+i) * W i z else 0 := by
      intro b hb i hi
      rw [h z hz _ (by nlinarith), show (b*d+i)/d = b by rw [add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hi, zero_add],
        show (b*d+i)%d = i by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi], mul_ite, mul_zero]
    rw [two_mul, sum_range_add]
    have e0 := fun i hi => e 0 (by norm_num) i hi
    have e1 := fun i hi => e 1 (by norm_num) i hi
    simp only [zero_mul, zero_add, one_mul] at e0 e1
    rw [sum_congr rfl fun i hi => e0 i (mem_range.1 hi), sum_congr rfl fun i hi => e1 i (mem_range.1 hi)]
    rcases (show σ z = 0 ∨ σ z = 1 by omega) with q | q <;> rw [q] <;> simp
  have r : ∀ p, ∑ q ∈ range (2*d), A p q * (J p x * J q y) = (∑ j ∈ range d, A p (σ y*d+j) * W j y) * J p x := fun p => by
    rw [← one y (Or.inr rfl) hy fun q => A p q, sum_mul]; exact sum_congr rfl fun q _ => by ring
  rw [sum_congr rfl fun p _ => r p, one x (Or.inl rfl) hx fun p => ∑ j ∈ range d, A p (σ y*d+j) * W j y]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]; exact sum_congr rfl fun j _ => by ring

/-- Rows `2 i + t` that see only the arguments with `τ x = t`. -/
theorem group_low {d x y : ℕ} (A J : ℕ → ℕ → ℤ) (W : ℕ → ℕ → ℤ) (τ : ℕ → ℕ) (hx : τ x < 2) (hy : τ y < 2)
    (h : ∀ z, z = x ∨ z = y → ∀ p < 2*d, J p z = if τ z = p%2 then W (p/2) z else 0) :
    ∑ p ∈ range (2*d), ∑ q ∈ range (2*d), A p q * (J p x * J q y) =
      ∑ i ∈ range d, ∑ j ∈ range d, A (2*i+τ x) (2*j+τ y) * (W i x * W j y) := by
  have sp : ∀ f : ℕ → ℤ, ∑ p ∈ range (2*d), f p = ∑ i ∈ range d, (f (2*i) + f (2*i+1)) := by
    intro f
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show 2*(d+1) = 2*d+1+1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih fun z hz p hp => h z hz p (by omega)]; ring
  have one : ∀ z, z = x ∨ z = y → τ z < 2 → ∀ f : ℕ → ℤ, ∑ p ∈ range (2*d), f p * J p z = ∑ i ∈ range d, f (2*i+τ z) * W i z := by
    intro z hz hs f
    rw [sp]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [h z hz _ (by omega), h z hz _ (by omega), show 2*i%2 = 0 by omega, show (2*i+1)%2 = 1 by omega, show 2*i/2 = i by omega,
      show (2*i+1)/2 = i by omega]
    rcases (show τ z = 0 ∨ τ z = 1 by omega) with q | q <;> rw [q] <;> simp
  have r : ∀ p, ∑ q ∈ range (2*d), A p q * (J p x * J q y) = (∑ j ∈ range d, A p (2*j+τ y) * W j y) * J p x := fun p => by
    rw [← one y (Or.inr rfl) hy fun q => A p q, sum_mul]; exact sum_congr rfl fun q _ => by ring
  rw [sum_congr rfl fun p _ => r p, one x (Or.inl rfl) hx fun p => ∑ j ∈ range d, A p (2*j+τ y) * W j y]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]; exact sum_congr rfl fun j _ => by ring

theorem half_eq {d : ℕ} (hd : 0 < d) (α : ℕ) : α/(2*d)*d+α%(2*d)/2 = α/2 := by
  have h := Nat.div_add_mod α (2*d)
  have : α = 2*(α/(2*d)*d) + α%(2*d) := by nlinarith
  omega

/-- A block passes the test. -/
def Ok (w m : ℕ) (ts : List Tm) : Prop := ∃ b t c, chk w m ts b t c = true

/-- From the integer test to a statement on real matrices. -/
theorem Ok.pos {w m : ℕ} {ts : List Tm} (h : Ok w m ts) {den : ℝ} (hd : 0 < den) {T : Mat}
    (e : ∀ α < m, ∀ β < m, (semT w α β ts : ℝ) = den * T α β) : Pos m T := by
  obtain ⟨b, t, c, h⟩ := h
  intro f
  have := sound h f
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [e i (mem_range.1 hi) j (mem_range.1 hj), mul_assoc]] at this
  simp only [← mul_sum] at this
  exact nonneg_of_mul_nonneg_right this hd

/-! ### The family from stored tensors -/

/-- Rows of the tensors: `R i` holds entry `(t,o)` at `2 o + t`, `L i` holds `(s,o)` at `s d + o`, `U i` holds the first vectors. -/
structure Ten (d nb wt s wu su T : ℕ) (Rc Lc Uc : Code) : Prop where
  base : ∀ i < d, ∀ w < 2^nb, ∀ q < 2,
    ∑ o ∈ range d, iM wt s Rc i (2*o+(q+2*w)/2^nb) * iM wu su Uc o ((q+2*w)%2^nb) = ∑ o ∈ range d, iM wt s Lc i (q*d+o) * iM wu su Uc o w
  comm : ∀ i < d, ∀ t < 2, ∀ q < 2, ∀ o' < d,
    ∑ o ∈ range d, iM wt s Rc i (2*o+t) * iM wt s Lc o (q*d+o') = ∑ o ∈ range d, iM wt s Lc i (q*d+o) * iM wt s Rc o (2*o'+t)

noncomputable def vec (d nb wt s wu su T : ℕ) (Rc Uc : Code) : ℕ → ℕ → ℕ → ℝ
  | 0, i, w => (iM wu su Uc i w : ℝ)/2^(T*nb)
  | k+1, i, w => ∑ o ∈ range d, (iM wt s Rc i (2*o+w/2^(nb+k)) : ℝ)/2^T * vec d nb wt s wu su T Rc Uc k o (w%2^(nb+k))

theorem vec_R {d nb wt s wu su T : ℕ} {Rc Uc : Code} (k i : ℕ) {w : ℕ} (hw : w < 2^(nb+k)) (t : ℕ) :
    vec d nb wt s wu su T Rc Uc (k+1) i (w+2^(nb+k)*t) = ∑ o ∈ range d, (iM wt s Rc i (2*o+t) : ℝ)/2^T * vec d nb wt s wu su T Rc Uc k o w := by
  rw [vec, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]

theorem vec_L {d nb wt s wu su T : ℕ} {Rc Lc Uc : Code} (h : Ten d nb wt s wu su T Rc Lc Uc) : ∀ k, ∀ i < d, ∀ w < 2^(nb+k), ∀ q < 2,
    vec d nb wt s wu su T Rc Uc (k+1) i (q+2*w) = ∑ o ∈ range d, (iM wt s Lc i (q*d+o) : ℝ)/2^T * vec d nb wt s wu su T Rc Uc k o w
  | 0, i, hi, w, hw, q, hq => by
    have e := congrArg (Int.cast : ℤ → ℝ) (h.base i hi w hw q hq)
    push_cast at e
    simp only [vec, add_zero, div_mul_div_comm, ← sum_div]
    rw [e]
  | k+1, i, hi, w, hw, q, hq => by
    have p : 0 < 2^(nb+k) := by positivity
    have l := Nat.mod_lt w p
    have t : w/2^(nb+k) < 2 := by rw [Nat.div_lt_iff_lt_mul p, mul_comm, ← pow_succ]; exact hw
    have ew := Nat.mod_add_div w (2^(nb+k))
    have s1 : q+2*w = (q+2*(w%2^(nb+k))) + 2^(nb+(k+1))*(w/2^(nb+k)) := by
      conv_lhs => rw [← ew]
      rw [show nb+(k+1) = (nb+k)+1 by ring, pow_succ]; ring
    have b : q+2*(w%2^(nb+k)) < 2^(nb+(k+1)) := by rw [show nb+(k+1) = (nb+k)+1 by ring, pow_succ]; omega
    rw [s1, vec_R (k+1) i b, sum_congr rfl fun o ho => by rw [vec_L h k o (mem_range.1 ho) _ l q hq]]
    conv_rhs => rw [sum_congr rfl fun o _ => by rw [show vec d nb wt s wu su T Rc Uc (k+1) o w = vec d nb wt s wu su T Rc Uc (k+1) o (w%2^(nb+k) + 2^(nb+k)*(w/2^(nb+k))) by rw [ew],
      vec_R k o l]]
    simp only [mul_sum]
    rw [sum_comm]
    symm
    rw [sum_comm]
    symm
    refine sum_congr rfl fun o' ho' => ?_
    have e := congrArg (Int.cast : ℤ → ℝ) (h.comm i hi _ t q hq o' (mem_range.1 ho'))
    push_cast at e
    have f : ∀ (f g : ℕ → ℝ) (v : ℝ), ∑ o ∈ range d, f o/2^T * (g o/2^T * v) = (∑ o ∈ range d, f o * g o) * (v/(2^T*2^T)) := fun f g v => by
      rw [sum_mul]; exact sum_congr rfl fun o _ => by field_simp
    rw [f, f, e]

noncomputable def fam {d nb wt s wu su T : ℕ} {Rc Lc Uc : Code} (h : Ten d nb wt s wu su T Rc Lc Uc) : Fam d nb where
  V := vec d nb wt s wu su T Rc Uc
  R i t o := (iM wt s Rc i (2*o+t) : ℝ)/2^T
  L i q o := (iM wt s Lc i (q*d+o) : ℝ)/2^T
  hR k i _ w hw t _ := vec_R k i hw t
  hL k i hi w hw q hq := vec_L h k i hi w hw q hq

/-! ### Levels and closings -/

/-- The stored rows that combine a tensor or a word with a free site. -/
structure Rows (d nb wt s wu su : ℕ) (Rc Lc Uc RR LL E1 E2 : Code) : Prop where
  d0 : 0 < d
  rr : ∀ p < 2*d, ∀ α < 4*d, iM wt s RR p α = if α/(2*d) = p/d then iM wt s Rc (p%d) (α%(2*d)) else 0
  ll : ∀ p < 2*d, ∀ α < 4*d, iM wt s LL p α = if α%2 = p%2 then iM wt s Lc (p/2) (α/(2*d)*d+α%(2*d)/2) else 0
  e1 : ∀ p < 2*d, ∀ x < 2^(nb+1), iM wu su E1 p x = if x%2 = p/d then iM wu su Uc (p%d) (x/2) else 0
  e2 : ∀ p < 2*d, ∀ x < 2^(nb+1), iM wu su E2 p x = if x/2^nb = p%2 then iM wu su Uc (p/2) (x%2^nb) else 0

section
variable {d nb' wt s wu su T : ℕ} {Rc Lc Uc RR LL E1 E2 : Code} (h : Ten d (nb'+1) wt s wu su T Rc Lc Uc) (r : Rows d (nb'+1) wt s wu su Rc Lc Uc RR LL E1 E2)
variable (u sP B : ℕ) (A : Code) {α β : ℕ}

theorem lt4 {d α : ℕ} (hd : 0 < d) (hα : α < 4*d) : α/(2*d) < 2 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega

include r in
theorem cR_sem (hα : α < 4*d) (hβ : β < 4*d) (c : ℤ) : ((Tm.cj c (2*d) u sP A s RR).sem wt α β : ℝ) =
    c * (2^B*(2^T*2^T)) * (fam h).cR (mk u sP B A) α β := by
  have m : ∀ x, 2*(x%(2*d)/2)+x%2 = x%(2*d) := fun x => by
    have : x%(2*d)%2 = x%2 := Nat.mod_mod_of_dvd _ (dvd_mul_right 2 d)
    omega
  rw [cj_sem]
  erw [group_high r.d0 (iM u sP A) (iM wt s RR) (fun i x => iM wt s Rc i (x%(2*d))) (fun x => x/(2*d)) (lt4 r.d0 hα) (lt4 r.d0 hβ)
    (by rintro z (rfl | rfl) p hp; exacts [r.rr p hp _ hα, r.rr p hp _ hβ])]
  push_cast
  rw [mul_assoc]; congr 1
  rw [Fam.cR, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  show _ = _ * ((iM u sP A _ _ : ℝ)/2^B * ((iM wt s Rc i (2*(α%(2*d)/2)+α%2) : ℝ)/2^T * ((iM wt s Rc j (2*(β%(2*d)/2)+β%2) : ℝ)/2^T)))
  rw [m, m]; field_simp

include r in
theorem cL_sem (hα : α < 4*d) (hβ : β < 4*d) (c : ℤ) : ((Tm.cj c (2*d) u sP A s LL).sem wt α β : ℝ) =
    c * (2^B*(2^T*2^T)) * (fam h).cL (mk u sP B A) α β := by
  rw [cj_sem]
  erw [group_low (iM u sP A) (iM wt s LL) (fun i x => iM wt s Lc i (x/(2*d)*d+x%(2*d)/2)) (fun x => x%2) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (by rintro z (rfl | rfl) p hp; exacts [r.ll p hp _ hα, r.ll p hp _ hβ])]
  push_cast
  rw [mul_assoc]; congr 1
  rw [Fam.cL, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  show _ = _ * ((iM u sP A _ _ : ℝ)/2^B * ((iM wt s Lc i (α/(2*d)*d+α%(2*d)/2) : ℝ)/2^T * ((iM wt s Lc j (β/(2*d)*d+β%(2*d)/2) : ℝ)/2^T)))
  field_simp

theorem eR_sem (c : ℤ) : ((Tm.cj c d u sP A s Rc).sem wt α β : ℝ) = c * (2^B*(2^T*2^T)) * (fam h).eR (mk u sP B A) α β := by
  have m : ∀ x, 2*(x/2)+x%2 = x := fun x => by omega
  rw [cj_sem]; push_cast
  rw [mul_assoc]; congr 1
  rw [Fam.eR, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  show _ = _ * ((iM u sP A _ _ : ℝ)/2^B * ((iM wt s Rc i (2*(α/2)+α%2) : ℝ)/2^T * ((iM wt s Rc j (2*(β/2)+β%2) : ℝ)/2^T)))
  rw [m, m]; simp only [iM]; field_simp

theorem eL_sem (c : ℤ) : ((Tm.cj c d u sP A s Lc).sem wt α β : ℝ) = c * (2^B*(2^T*2^T)) * (fam h).eL (mk u sP B A) α β := by
  have m : ∀ x, x/d*d+x%d = x := fun x => Nat.div_add_mod' x d
  rw [cj_sem]; push_cast
  rw [mul_assoc]; congr 1
  rw [Fam.eL, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  show _ = _ * ((iM u sP A _ _ : ℝ)/2^B * ((iM wt s Lc i (α/d*d+α%d) : ℝ)/2^T * ((iM wt s Lc j (β/d*d+β%d) : ℝ)/2^T)))
  rw [m, m]; simp only [iM]; field_simp

theorem en_real (i j : ℕ) : (en u sP (A i) j : ℝ) = 2^B * mk u sP B A i j := by
  show _ = 2^B * ((en u sP (A i) j : ℝ)/2^B); field_simp

theorem pR_sem {w D : ℕ} (hβ : β < 2*D) (c : ℤ) : ((tl c D u sP A).sem w α β : ℝ) = c * 2^B * Fam.pR (mk u sP B A) α β := by
  rw [tl_sem hβ, Fam.pR]
  split_ifs
  · push_cast; rw [en_real u sP B]; ring
  · simp
theorem oR_sem (hd : 0 < d) (hβ : β < 4*d) (c : ℤ) : ((tl c (2*d) u sP A).sem wt α β : ℝ) = c * 2^B * Fam.oR d (mk u sP B A) α β := by
  rw [pR_sem u sP B A (by omega), Fam.oR, Fam.pR, half_eq hd, half_eq hd]
theorem oL_sem (hd : 0 < d) (c : ℤ) : ((th c (2*d) u sP A).sem wt α β : ℝ) = c * 2^B * Fam.oL d (mk u sP B A) α β := by
  rw [th_sem (by omega), Fam.oL]
  split_ifs
  · push_cast; rw [en_real u sP B]; ring
  · simp
theorem pL_sem {w D : ℕ} (hd : 0 < D) (c : ℤ) : ((th c D u sP A).sem w α β : ℝ) = c * 2^B * Fam.pL D (mk u sP B A) α β := by
  rw [th_sem hd, Fam.pL]
  split_ifs
  · push_cast; rw [en_real u sP B]; ring
  · simp
theorem id_sem {w D : ℕ} (hα : α < D) (hβ : β < D) (c : ℤ) : ((th c D u sP A).sem w α β : ℝ) = c * 2^B * mk u sP B A α β := by
  rw [th_sem (by omega), Nat.div_eq_of_lt hα, Nat.div_eq_of_lt hβ, if_pos rfl, Nat.mod_eq_of_lt hα, Nat.mod_eq_of_lt hβ]
  push_cast; rw [en_real u sP B]; ring

/-! The terms of one level. -/

/-- One level of a flow. `nx`: there is a next level. -/
def lvlT (d s u sP : ℕ) (c1 c2 c3 c4 c5 : ℤ) (z : ℕ) (RR LL P P' R P1 R1 : Code) (nx : Bool) : List Tm :=
  tl c1 (2*d) u sP P :: tl c2 (2*d) u sP P' :: th c3 (2*d) u sP R ::
    .dg (fun α => cond (Nat.beq α (Nat.mul 2 z)) c4 0) (Int.natAbs c4) (fun α => α) ::
    cond nx [.cj (Int.neg c5) (2*d) u sP P1 s RR, .cj (Int.neg c5) (2*d) u sP R1 s LL] []

include r in
theorem lvlT_sem {K k z : ℕ} {c1 c2 c3 c4 c5 : ℤ} {D u' v w : ℝ} {P P' R P1 R1 : Code} {nx : Bool} (hx : nx = decide (k+1 < K))
    (h1 : (c1:ℝ) = D*u') (h2 : (c2:ℝ) = D*v) (h3 : (c3:ℝ) = D) (h4 : (c4:ℝ) = D*2^B*w) (h5 : (c5:ℝ)*(2^T*2^T) = D) (hα : α < 4*d) (hβ : β < 4*d) :
    (semT wt α β (lvlT d s u sP c1 c2 c3 c4 c5 z RR LL P P' R P1 R1 nx) : ℝ) =
      D*2^B * (fam h).lvl K k u' v w (mk u sP B P) (mk u sP B P') (mk u sP B R) (mk u sP B P1) (mk u sP B R1) z α β := by
  have g : (((Tm.dg (fun α => cond (Nat.beq α (Nat.mul 2 z)) c4 0) (Int.natAbs c4) (fun α => α)).sem wt α β : ℤ) : ℝ) = c4 * unit (2*z) α β := by
    rw [dg_sem, unit]
    by_cases e : α = 2*z
    · have : Nat.beq α (Nat.mul 2 z) = true := by rw [Nat.beq_eq]; exact e
      rw [this]
      by_cases f : β = α
      · rw [if_pos f, if_pos ⟨e, f.trans e⟩]; simp
      · rw [if_neg f, if_neg (fun q => f (q.2.trans q.1.symm)), mul_zero, mul_zero, Int.cast_zero]
    · have : Nat.beq α (Nat.mul 2 z) = false := by
        cases q : Nat.beq α (Nat.mul 2 z)
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true q) e
      rw [this, if_neg (show ¬(α = 2*z ∧ β = 2*z) from fun q => e q.1)]; simp
  have hd := r.d0
  subst hx
  by_cases c : k+1 < K
  · simp only [lvlT, decide_eq_true c, cond_true, semT]
    push_cast
    rw [g, oR_sem u sP B P hd hβ, oR_sem u sP B P' hd hβ, oL_sem u sP B R hd, cR_sem h r u sP B P1 hα hβ, cL_sem h r u sP B R1 hα hβ, Fam.lvl, if_pos c,
      h1, h2, h3, h4, show ((Int.neg c5 : ℤ):ℝ) = -(c5:ℝ) from Int.cast_neg c5, ← h5]
    ring
  · simp only [lvlT, decide_eq_false c, cond_false, semT]
    push_cast
    rw [g, oR_sem u sP B P hd hβ, oR_sem u sP B P' hd hβ, oL_sem u sP B R hd, Fam.lvl, if_neg c, h1, h2, h3, h4]
    ring

/-- A closing on the left, with scale `4^T 2^B`. -/
def lvLT (d s u sP : ℕ) (c5 : ℤ) (Rc X C X1 : Code) (nx : Bool) : List Tm :=
  tl c5 d u sP X :: th c5 (2*d) u sP C :: cond nx [.cj (-1) d u sP X1 s Rc] []
def lvRT (d s u sP : ℕ) (c5 : ℤ) (Lc X A X1 : Code) (nx : Bool) : List Tm :=
  th c5 d u sP X :: th c5 (2*d) u sP A :: cond nx [.cj (-1) d u sP X1 s Lc] []

theorem lvLT_sem {K k : ℕ} {c5 : ℤ} {X C X1 : Code} {nx : Bool} (hx : nx = decide (k+1 < K)) (h5 : (c5:ℝ) = 2^T*2^T) (hα : α < 2*d) (hβ : β < 2*d) :
    (semT wt α β (lvLT d s u sP c5 Rc X C X1 nx) : ℝ) = (2^T*2^T)*2^B * (fam h).lvL K k (mk u sP B X) (mk u sP B C) (mk u sP B X1) α β := by
  subst hx
  by_cases c : k+1 < K
  · simp only [lvLT, decide_eq_true c, cond_true, semT]
    push_cast
    rw [pR_sem u sP B X hβ, id_sem u sP B C hα hβ, eR_sem h u sP B X1, Fam.lvL, if_pos c, h5]
    push_cast; ring
  · simp only [lvLT, decide_eq_false c, cond_false, semT]
    push_cast
    rw [pR_sem u sP B X hβ, id_sem u sP B C hα hβ, Fam.lvL, if_neg c, h5]; ring

theorem lvRT_sem {K k : ℕ} {c5 : ℤ} {X A X1 : Code} {nx : Bool} (hd : 0 < d) (hx : nx = decide (k+1 < K)) (h5 : (c5:ℝ) = 2^T*2^T) (hα : α < 2*d) (hβ : β < 2*d) :
    (semT wt α β (lvRT d s u sP c5 Lc X A X1 nx) : ℝ) = (2^T*2^T)*2^B * (fam h).lvR K k (mk u sP B X) (mk u sP B A) (mk u sP B X1) α β := by
  subst hx
  by_cases c : k+1 < K
  · simp only [lvRT, decide_eq_true c, cond_true, semT]
    push_cast
    rw [pL_sem u sP B X hd, id_sem u sP B A hα hβ, eL_sem h u sP B X1, Fam.lvR, if_pos c, h5]
    push_cast; ring
  · simp only [lvRT, decide_eq_false c, cond_false, semT]
    push_cast
    rw [pL_sem u sP B X hd, id_sem u sP B A hα hβ, Fam.lvR, if_neg c, h5]; ring

end

end Theory.KitaevCut.Cert
