import Kitaev.Gap.LComp
import Kitaev.Cut.Data

/-! The vectors with definite end spins from stored tensors, and the kernel terms of levels and
closings. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.LCert
open Finset KitaevCut KitaevCut.Block KitaevCut.Window KitaevCut.Cert KitaevGap.Window

/-! ### Bookkeeping: index `s d + p` for first spin `s`; the vectors with last spin 1 are `d0, …,
d0+d-1` -/

def Ls (d0 d i : ℕ) : ℕ := cond (Nat.ble d0 i) (cond (Nat.ble (Nat.add d0 d) i) 0 1) 0
def Rl (d0 d i : ℕ) : ℕ :=
  cond (Nat.ble d0 i) (cond (Nat.ble (Nat.add d0 d) i) (Nat.sub i d) (Nat.sub i d0)) i
def Pl (d0 d t q : ℕ) : ℕ := cond (Nat.beq t 1) (Nat.add d0 q) (cond (Nat.ble d0 q) (Nat.add q d) q)

theorem cond_ble {α : Type*} (a b : ℕ) (x y : α) :
    cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  split_ifs with h
  · rw [ble_t h]; rfl
  · rw [ble_f h]; rfl
theorem cond_beq' {α : Type*} (a b : ℕ) (x y : α) :
    cond (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · subst h; rw [if_pos rfl, show Nat.beq a a = true from Nat.beq_refl a]; rfl
  · rw [if_neg h]; cases q : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true q) h

theorem Ls_eq (d0 d i : ℕ) : Ls d0 d i = if d0 ≤ i ∧ i < d0+d then 1 else 0 := by
  rw [Ls, cond_ble, cond_ble]
  show (if d0 ≤ i then if d0+d ≤ i then 0 else 1 else 0) = _
  split_ifs <;> omega
theorem Rl_eq (d0 d i : ℕ) :
    Rl d0 d i = if d0 ≤ i then (if d0+d ≤ i then i-d else i-d0) else i := by
  rw [Rl, cond_ble, cond_ble]; rfl
theorem Pl_eq (d0 d t q : ℕ) : Pl d0 d t q = if t = 1 then d0+q else if d0 ≤ q then q+d else q := by
  rw [Pl, cond_beq', cond_ble]; rfl

def lab (d0 d : ℕ) (h : d0 ≤ d) : Lab d where
  fs i := i/d
  ls := Ls d0 d
  rf i := i%d
  rl := Rl d0 d
  pf s q := s*d+q
  pl := Pl d0 d
  hf i hi := by
    have : 0 < d := by omega
    exact ⟨by rw [Nat.div_lt_iff_lt_mul this]; exact hi, Nat.mod_lt _ this, Nat.div_add_mod' i d⟩
  hl i hi := by
    rw [Ls_eq, Rl_eq]
    by_cases h1 : d0 ≤ i <;> by_cases h2 : d0+d ≤ i
    · rw [if_neg (by omega), if_pos h1, if_pos h2]; refine ⟨by omega, by omega, ?_⟩
      rw [Pl_eq, if_neg (by norm_num), if_pos (by omega)]; omega
    · rw [if_pos ⟨h1, by omega⟩, if_pos h1, if_neg h2]; refine ⟨by omega, by omega, ?_⟩
      rw [Pl_eq, if_pos rfl]; omega
    · omega
    · rw [if_neg (by omega), if_neg h1]; refine ⟨by omega, by omega, ?_⟩
      rw [Pl_eq, if_neg (by norm_num), if_neg h1]
  hpf s hs p hp := by
    refine ⟨?_, ?_, ?_⟩
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> omega
    · exact (Fam.decL hp).1
    · exact (Fam.decL hp).2
  hpl t ht p hp := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · rw [Pl_eq, if_neg (by norm_num)]
      split_ifs with c
      · exact ⟨by omega, by rw [Ls_eq, if_neg (by omega)],
            by rw [Rl_eq, if_pos (by omega), if_pos (by omega)]; omega⟩
      · exact ⟨by omega, by rw [Ls_eq, if_neg (by omega)], by rw [Rl_eq, if_neg c]⟩
    · rw [Pl_eq, if_pos rfl]
      exact ⟨by omega, by rw [Ls_eq, if_pos (by omega)],
          by rw [Rl_eq, if_pos (by omega), if_neg (by omega)]; omega⟩

/-! ### The family -/

/-- The tensors respect the end spins. -/
structure Ends (d0 d nb wt s wu su : ℕ) (Rc Uc : Code) : Prop where
  r : ∀ i < 2*d, ∀ t < 2, ∀ o < 2*d, iM wt s Rc i (2*o+t) ≠ 0 → t = Ls d0 d i ∧ o/d = i/d
  u : ∀ i < 2*d, ∀ w < 2^nb, iM wu su Uc i w ≠ 0 → w%2 = i/d ∧ w/2^(nb-1) = Ls d0 d i

noncomputable def lfam {d0 d nb wt s wu su T : ℕ} {Rc Lc Uc : Code} (h : d0 ≤ d) (h1 : 1 ≤ nb)
    (t : Ten (2*d) nb wt s wu su T Rc Lc Uc)
    (e : Ends d0 d nb wt s wu su Rc Uc) : LFam d nb (lab d0 d h) where
  toFam := fam t
  nb1 := h1
  van k := by
    induction k with
    | zero =>
      intro i hi w hw z
      refine e.u i hi w hw fun c => z ?_
      show (iM wu su Uc i w : ℝ)/_ = 0
      rw [c]; simp
    | succ k ih =>
      intro i hi w hw z
      have hw : w < 2^(nb+k+1) := hw
      have q : w/2^(nb+k) < 2 := LFam.two_div hw
      have z : ∑ o ∈ range (2*d), (iM wt s Rc i (2*o+w/2^(nb+k)) : ℝ)/2^T * (fam t).V k o
          (w%2^(nb+k)) ≠ 0 := z
      obtain ⟨o, ho, zo⟩ := exists_ne_zero_of_sum_ne_zero z
      have ho := mem_range.1 ho
      have z1 : iM wt s Rc i (2*o+w/2^(nb+k)) ≠ 0 := fun c => zo (by rw [c]; simp)
      have z2 : (fam t).V k o (w%2^(nb+k)) ≠ 0 := fun c => zo (by rw [c]; simp)
      obtain ⟨r1, r2⟩ := e.r i hi _ q o ho z1
      obtain ⟨i1, -⟩ := ih o ho _ (Nat.mod_lt _ (by positivity)) z2
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ nb+k by omega)
      have m2 : w%2^(nb+k)%2 = w%2 := by
        rw [hm]; exact Nat.mod_mod_of_dvd _ ⟨2^m, by rw [pow_succ]; ring⟩
      rw [m2] at i1
      exact ⟨i1.trans r2, by rw [show nb+(k+1)-1 = nb+k by omega]; exact r1⟩

/-- The stored rows. -/
structure RowsL (d0 d nb wt s wu su : ℕ) (Rc Lc Uc : Code) (RR LL RL : ℕ → Code) (LX : Code)
    (E1 E2 : ℕ → Code) : Prop where
  rr : ∀ t < 2, ∀ p < d, ∀ i < 2*d, iM wt s (RR t) p i = iM wt s Rc (Pl d0 d t p) (2*i+t)
  ll : ∀ q < 2, ∀ p < d, ∀ i < 2*d, iM wt s (LL q) p i = iM wt s Lc (q*d+p) (q*(2*d)+i)
  rl : ∀ q < 2, ∀ p < d, ∀ i < 2*d, iM wt s (RL q) p i = iM wt s Rc (q*d+p) (2*(q*d+i%d)+i/d)
  lx : ∀ p < d, ∀ i < 2*d, iM wt s LX p i = iM wt s Lc (Pl d0 d 1 p) (i/d*(2*d)+Pl d0 d 1 (i%d))
  e1 : ∀ t < 2, ∀ p < d, ∀ x < 2^(nb-1), iM wu su (E1 t) p x
      = iM wu su Uc (Pl d0 d t p) (x+2^(nb-1)*t)
  e2 : ∀ q < 2, ∀ p < d, ∀ x < 2^(nb-1), iM wu su (E2 q) p x = iM wu su Uc (q*d+p) (q+2*x)

/-! ### Stored blocks and their terms -/
section
variable (d u a B : ℕ)

/-- Four blocks `d × d`, rows `(2s+t) d + p`. -/
noncomputable def bk (A : Code) : Blk := fun s t i j => mk u a B A ((2*s+t)*d+i) j
/-- Two blocks `d × d`, rows `s d + p`. -/
noncomputable def ck (A : Code) : Blk := fun s _ i j => mk u a B A (s*d+i) j

theorem mk_en (A : Code) (i j : ℕ) : (en u a (A i) j : ℝ) = 2^B * mk u a B A i j := by
  show _ = 2^B * ((en u a (A i) j : ℝ)/2^B); field_simp

/-- A term with rows `f` and one block of columns. -/
theorem pl_real {w D α β : ℕ} {c : ℕ → ℤ} {cb s : ℕ} {A : Code} {f o : ℕ → ℕ} {P : Prop}
    [Decidable P] {r : ℕ} (hr : P → r < D)
    (h : ∀ q < D, (β = o α + s*q ↔ P ∧ q = r)) :
    ((Tm.pl c cb D u a A f s o).sem w α β : ℝ) = c α * 2^B * if P then mk u a B A (f α) r else 0 :=
  by
  have e : (Tm.pl c cb D u a A f s o).sem w α β = c α * if P then en u a (A (f α)) r else 0 := by
    show c α * (∑ q ∈ range D, if β = o α + s*q then en u a (A (f α)) q else 0) = _
    rw [pl_sum (r := r) (P := P) (fun q => o α + s*q) _ hr h]
  rw [e]
  split_ifs
  · push_cast; rw [mk_en u a B]; ring
  · simp
theorem pg_real {w D α β : ℕ} {c : ℕ → ℤ} {cb : ℕ} {A : Code} {f : ℕ → ℕ} {pos : ℕ → ℕ → ℕ}
    {P : Prop} [Decidable P] {r : ℕ} (hr : P → r < D)
    (h : ∀ q < D, (β = pos q α ↔ P ∧ q = r)) :
    ((Tm.pg c cb D u a A f pos).sem w α β : ℝ) = c α * 2^B * if P then mk u a B A (f α) r else 0 :=
  by
  have e : (Tm.pg c cb D u a A f pos).sem w α β = c α * if P then en u a (A (f α)) r else 0 := by
    show c α * (∑ q ∈ range D, if β = pos q α then en u a (A (f α)) q else 0) = _
    rw [pl_sum (r := r) (P := P) (fun q => pos q α) _ hr h]
  rw [e]
  split_ifs
  · push_cast; rw [mk_en u a B]; ring
  · simp
end

/-- Column `q` of the block that holds `α`: `d (α/d) + q`. -/
theorem col_iff {d α β q : ℕ} (hq : q < d) : β = d*(α/d) + 1*q ↔ α/d = β/d ∧ q = β%d := by
  have hd : 0 < d := by omega
  rw [one_mul]
  constructor
  · intro e
    have e1 : β/d = α/d := by rw [e, Nat.mul_add_div hd, Nat.div_eq_of_lt hq, add_zero]
    have e2 : β%d = q := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
    exact ⟨e1.symm, e2.symm⟩
  · rintro ⟨h, rfl⟩; rw [h]; exact (Nat.div_add_mod β d).symm

/-- Blocks by the last spin of the middle, first spin `s`. -/
def tP (c : ℤ) (d0 d u a : ℕ) (A : Code) (s : ℕ) : Tm :=
  .pg (fun _ => c) (Int.natAbs c) d u a A (fun α => Nat.add
      (Nat.mul (Nat.add (Nat.mul 2 s) (Ls d0 d α)) d) (Rl d0 d α))
      (fun q α => Pl d0 d (Ls d0 d α) q)
/-- Blocks by the first spin of the middle, last spin `t`. -/
def tQ (c : ℤ) (d u a : ℕ) (A : Code) (t : ℕ) : Tm :=
  .pl (fun _ => c) (Int.natAbs c) d u a A (fun α => Nat.add
      (Nat.mul (Nat.add (Nat.mul 2 (Nat.div α d)) t) d) (Nat.mod α d)) 1
      (fun α => Nat.mul d (Nat.div α d))
/-- Two blocks along the diagonal. -/
def tC (c : ℤ) (d u a : ℕ) (A : Code) : Tm :=
  .pl (fun _ => c) (Int.natAbs c) d u a A (fun α => α) 1 (fun α => Nat.mul d (Nat.div α d))
/-- The block `s` twice along the diagonal. -/
def tD (c : ℤ) (d u a : ℕ) (A : Code) (s : ℕ) : Tm :=
  .pl (fun _ => c) (Int.natAbs c) d u a A (fun α => Nat.add (Nat.mul s d) (Nat.mod α d)) 1
      (fun α => Nat.mul d (Nat.div α d))
/-- The blocks `(s, 0)` and `(s, 1)` along the diagonal. -/
def tE (c : ℤ) (d u a : ℕ) (A : Code) (s : ℕ) : Tm :=
  .pl (fun _ => c) (Int.natAbs c) d u a A (fun α => Nat.add
      (Nat.mul (Nat.add (Nat.mul 2 s) (Nat.div α d)) d) (Nat.mod α d)) 1
      (fun α => Nat.mul d (Nat.div α d))
/-- One block. -/
def tF (c : ℤ) (d u a : ℕ) (A : Code) (s : ℕ) :
    Tm := .pl (fun _ => c) (Int.natAbs c) d u a A (fun α => Nat.add (Nat.mul s d) α) 1 (fun _ => 0)
/-- One entry. -/
def tU (c : ℤ) (z : ℕ) : Tm := .dg (fun α => cond (Nat.beq α z) c 0) (Int.natAbs c) (fun α => α)
/-- Block `r` of a stored matrix. -/
def rowsAt (A : Code) (d r : ℕ) : Code := fun p => A (Nat.add (Nat.mul r d) p)

section
variable {d0 d : ℕ} (h0 : d0 ≤ d) (u a B : ℕ) (A : Code) {w α β : ℕ}

theorem tP_sem (hα : α < 2*d) (hβ : β < 2*d) (c : ℤ) (s : ℕ) :
    ((tP c d0 d u a A s).sem w α β : ℝ) = c * 2^B * LFam.oP (lab d0 d h0) (bk d u a B A) s α β := by
  obtain ⟨a1, a2, a3⟩ := (lab d0 d h0).hl α hα
  obtain ⟨b1, b2, b3⟩ := (lab d0 d h0).hl β hβ
  have a1 : Ls d0 d α < 2 := a1
  have b1 : Ls d0 d β < 2 := b1
  have b2 : Rl d0 d β < d := b2
  have b3 : Pl d0 d (Ls d0 d β) (Rl d0 d β) = β := b3
  have := pg_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := d)
      (A := A) (f := fun α => (2*s+Ls d0 d α)*d+Rl d0 d α)
    (pos := fun q α => Pl d0 d (Ls d0 d α) q) (P := Ls d0 d α = Ls d0 d β) (r := Rl d0 d β)
        (fun _ => b2) fun q hq => by
      obtain ⟨-, c2, c3⟩ := (lab d0 d h0).hpl _ a1 q hq
      have c2 : Ls d0 d (Pl d0 d (Ls d0 d α) q) = Ls d0 d α := c2
      have c3 : Rl d0 d (Pl d0 d (Ls d0 d α) q) = q := c3
      constructor
      · intro e; rw [e]; exact ⟨c2.symm, c3.symm⟩
      · rintro ⟨e, rfl⟩; rw [e]; exact b3.symm
  exact this

theorem tQ_sem (hβ : β < 2*d) (c : ℤ) (t : ℕ) :
    ((tQ c d u a A t).sem w α β : ℝ) = c * 2^B * LFam.oQ (lab d0 d h0) (bk d u a B A) t α β := by
  have hd : 0 < d := by omega
  exact pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := d)
      (A := A) (f := fun α => (2*(α/d)+t)*d+α%d)
    (s := 1) (o := fun α => d*(α/d)) (P := α/d = β/d) (r := β%d) (fun _ => Nat.mod_lt _ hd) fun q hq
        => col_iff hq

theorem tC_sem (hβ : β < 2*d) (c : ℤ) :
    ((tC c d u a A).sem w α β : ℝ) = c * 2^B * LFam.oQ (lab d0 d h0) (ck d u a B A) 0 α β := by
  have hd : 0 < d := by omega
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := d)
      (A := A) (f := fun α => α)
    (s := 1) (o := fun α => d*(α/d)) (P := α/d = β/d) (r := β%d) (fun _ => Nat.mod_lt _ hd) fun q hq
        => col_iff hq
  refine this.trans ?_
  show _ = c * 2^B * if α/d = β/d then mk u a B A (α/d*d+α%d) (β%d) else 0
  rw [Nat.div_add_mod']

theorem tD_sem (hd : 0 < d) (c : ℤ) (s : ℕ) :
    ((tD c d u a A s).sem w α β : ℝ) = c * 2^B * if α/d = β/d then ck d u a B A s 0 (α%d) (β%d) else
    0 :=
  pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := d) (A := A)
      (f := fun α => s*d+α%d)
    (s := 1) (o := fun α => d*(α/d)) (P := α/d = β/d) (r := β%d) (fun _ => Nat.mod_lt _ hd) fun q hq
        => col_iff hq
theorem tE_sem (hd : 0 < d) (c : ℤ) (s : ℕ) :
    ((tE c d u a A s).sem w α β : ℝ) = c * 2^B * if α/d = β/d then bk d u a B A s (α/d) (α%d) (β%d)
    else 0 :=
  pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := d) (A := A)
      (f := fun α => (2*s+α/d)*d+α%d)
    (s := 1) (o := fun α => d*(α/d)) (P := α/d = β/d) (r := β%d) (fun _ => Nat.mod_lt _ hd) fun q hq
        => col_iff hq
/-- The blocks `(0, 1)` and `(1, 1)`. -/
theorem tQ_sem' (hd : 0 < d) (c : ℤ) (t : ℕ) :
    ((tQ c d u a A t).sem w α β : ℝ) = c * 2^B * if α/d = β/d then bk d u a B A (α/d) t (α%d) (β%d)
    else 0 :=
  pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := d) (A := A)
      (f := fun α => (2*(α/d)+t)*d+α%d)
    (s := 1) (o := fun α => d*(α/d)) (P := α/d = β/d) (r := β%d) (fun _ => Nat.mod_lt _ hd) fun q hq
        => col_iff hq
theorem tF_sem (hβ : β < d) (c : ℤ) (s : ℕ) :
    ((tF c d u a A s).sem w α β : ℝ) = c * 2^B * ck d u a B A s 0 α β := by
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := d)
      (A := A) (f := fun α => s*d+α)
    (s := 1) (o := fun _ => 0) (P := True) (r := β) (fun _ => hβ) fun q hq => by simp [eq_comm]
  rw [if_pos trivial] at this
  exact this

theorem tU_sem (c : ℤ) (z : ℕ) : ((tU c z).sem w α β : ℝ) = if α = z ∧ β = z then (c:ℝ) else 0 := by
  show ((cond (Nat.beq α z) c 0 * (if β = α then 1 else 0) : ℤ):ℝ) = _
  rw [cond_beq]
  by_cases e : α = z
  · subst e
    by_cases f : β = α
    · rw [if_pos rfl, if_pos f, if_pos ⟨rfl, f⟩]; simp
    · rw [if_pos rfl, if_neg f, if_neg (show ¬(α = α ∧ β = α) from fun h => f h.2)]; simp
  · rw [if_neg e, if_neg (show ¬(α = z ∧ β = z) from fun h => e h.1)]; simp
end

/-! ### Next levels -/
section
variable {d0 d nb wt s wu su T : ℕ} {Rc Lc Uc : Code} {RR LL RL : ℕ → Code} {LX : Code}
    {E1 E2 : ℕ → Code}
variable (h0 : d0 ≤ d) (h1 : 1 ≤ nb) (t : Ten (2*d) nb wt s wu su T Rc Lc Uc)
    (e : Ends d0 d nb wt s wu su Rc Uc)
  (r : RowsL d0 d nb wt s wu su Rc Lc Uc RR LL RL LX E1 E2) (u a B : ℕ) (A : Code) {α β : ℕ}

/-- A conjugated block with rows of a tensor. -/
theorem cj_real {w j D : ℕ} {J : Code} {G : ℕ → ℕ → ℝ} {S : ℝ} (hS : S ≠ 0) {M : Mat}
    (hM : ∀ p < D, ∀ q < D, (en u a (A p) q : ℝ) = 2^B * M p q)
    (hJ : ∀ p < D, (iM w j J p α : ℝ) = S * G p α ∧ (iM w j J p β : ℝ) = S * G p β) (c : ℤ) :
    ((Tm.cj c D u a A j J).sem w α β : ℝ) = c * (2^B*(S*S)) * ∑ p ∈ range D, ∑ q ∈ range D,
    M p q * (G p α * G q β) := by
  rw [cj_sem]; push_cast
  rw [mul_assoc, mul_sum _ _ (2^B*(S*S))]; congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have h1 : (en w j (J p) α : ℝ) = S * G p α := (hJ p (mem_range.1 hp)).1
  have h2 : (en w j (J q) β : ℝ) = S * G q β := (hJ q (mem_range.1 hq)).2
  rw [h1, h2, hM p (mem_range.1 hp) q (mem_range.1 hq)]; ring

include r in
theorem cP_sem (hα : α < 2*d) (hβ : β < 2*d) {q t' : ℕ} (ht : t' < 2) (c : ℤ) :
    ((Tm.cj c d u a (rowsAt A d (2*q+t')) s (RR t')).sem wt α β : ℝ)
    = c * (2^B*(2^T*2^T)) * (lfam h0 h1 t e).cP (bk d u a B A) q t' α β :=
  cj_real u a B (rowsAt A d (2*q+t')) (S := 2^T) (G :=
    fun p i => (iM wt s Rc (Pl d0 d t' p) (2*i+t') : ℝ)/2^T) (M := bk d u a B A q t') (by
    positivity)
    (fun p _ q' _ => mk_en u a B A _ _) (fun p hp => ⟨by rw [r.rr t' ht p hp α hα]; field_simp,
        by rw [r.rr t' ht p hp β hβ]; field_simp⟩) c

include r in
theorem cQ_sem (hα : α < 2*d) (hβ : β < 2*d) {q t' : ℕ} (hq : q < 2) (c : ℤ) :
    ((Tm.cj c d u a (rowsAt A d (2*q+t')) s (LL q)).sem wt α β : ℝ)
    = c * (2^B*(2^T*2^T)) * (lfam h0 h1 t e).cQ (bk d u a B A) q t' α β :=
  cj_real u a B (rowsAt A d (2*q+t')) (S := 2^T) (G :=
    fun p i => (iM wt s Lc (q*d+p) (q*(2*d)+i) : ℝ)/2^T) (M := bk d u a B A q t') (by positivity)
    (fun p _ q' _ => mk_en u a B A _ _) (fun p hp => ⟨by rw [r.ll q hq p hp α hα]; field_simp,
        by rw [r.ll q hq p hp β hβ]; field_simp⟩) c

include r in
theorem cQ_sem' (hα : α < 2*d) (hβ : β < 2*d) {q : ℕ} (hq : q < 2) (c : ℤ) :
    ((Tm.cj c d u a (rowsAt A d q) s (LL q)).sem wt α β : ℝ)
    = c * (2^B*(2^T*2^T)) * (lfam h0 h1 t e).cQ (ck d u a B A) q 0 α β :=
  cj_real u a B (rowsAt A d q) (S := 2^T) (G := fun p i => (iM wt s Lc (q*d+p) (q*(2*d)+i) : ℝ)/2^T)
      (M := ck d u a B A q 0) (by positivity)
    (fun p _ q' _ => mk_en u a B A _ _) (fun p hp => ⟨by rw [r.ll q hq p hp α hα]; field_simp,
        by rw [r.ll q hq p hp β hβ]; field_simp⟩) c

include r in
theorem cL_sem' (hα : α < 2*d) (hβ : β < 2*d) {q : ℕ} (hq : q < 2) (c : ℤ) :
    ((Tm.cj c d u a (rowsAt A d q) s (RL q)).sem wt α β : ℝ) = c * (2^B*(2^T*2^T)) *
      ∑ p ∈ range d, ∑ p' ∈ range d, ck d u a B A q 0 p p'
      * ((lfam h0 h1 t e).R ((lab d0 d h0).pf q p) (α/d) ((lab d0 d h0).pf q (α%d)) *
        (lfam h0 h1 t e).R ((lab d0 d h0).pf q p') (β/d) ((lab d0 d h0).pf q (β%d))) :=
  cj_real u a B (rowsAt A d q) (S := 2^T) (G :=
    fun p i => (iM wt s Rc (q*d+p) (2*(q*d+i%d)+i/d) : ℝ)/2^T) (M := ck d u a B A q 0) (by
    positivity)
    (fun p _ q' _ => mk_en u a B A _ _) (fun p hp => ⟨by rw [r.rl q hq p hp α hα]; field_simp,
        by rw [r.rl q hq p hp β hβ]; field_simp⟩) c

include r in
theorem cX_sem (hα : α < 2*d) (hβ : β < 2*d) (c : ℤ) :
    ((Tm.cj c d u a (rowsAt A d 0) s LX).sem wt α β : ℝ) = c * (2^B*(2^T*2^T)) *
      ∑ p ∈ range d, ∑ p' ∈ range d, ck d u a B A 0 0 p p'
      * ((lfam h0 h1 t e).L ((lab d0 d h0).pl 1 p) (α/d) ((lab d0 d h0).pl 1 (α%d)) *
        (lfam h0 h1 t e).L ((lab d0 d h0).pl 1 p') (β/d) ((lab d0 d h0).pl 1 (β%d))) :=
  cj_real u a B (rowsAt A d 0) (S := 2^T) (G :=
    fun p i => (iM wt s Lc (Pl d0 d 1 p) (i/d*(2*d)+Pl d0 d 1 (i%d)) : ℝ)/2^T)
      (M := ck d u a B A 0 0) (by positivity)
    (fun p _ q' _ => mk_en u a B A _ _) (fun p hp => ⟨by rw [r.lx p hp α hα]; field_simp,
        by rw [r.lx p hp β hβ]; field_simp⟩) c
end

/-! ### The tests of a level and of the closings -/

/-- One level for first spin `q` and last spin `t`: `c0` at the empty word, `c1 P + c2 P' + c3 R`,
next level with `c5`. -/
def lvT (d0 d u a s z : ℕ) (c0 c1 c2 c3 c5 : ℤ) (RR LL : ℕ → Code) (P P' R P1 R1 : Code) (q t : ℕ) :
    List Tm :=
  [tU (cond (Nat.beq (Nat.add q t) 0) c0 0) z, tP c1 d0 d u a P q, tP c2 d0 d u a P' q,
      tQ c3 d u a R t,
    .cj (Int.neg c5) d u a (rowsAt P1 d (Nat.add (Nat.mul 2 q) t)) s (RR t),
        .cj (Int.neg c5) d u a (rowsAt R1 d (Nat.add (Nat.mul 2 q) t)) s (LL q)]
/-- A closing on the right, first spin `q`. -/
def rtT (d0 d u a s : ℕ) (c3 c5 : ℤ) (LL : ℕ → Code) (C P C1 : Code) (q : ℕ) : List Tm :=
  [tC c3 d u a C, tP c3 d0 d u a P q, .cj (Int.neg c5) d u a (rowsAt C1 d q) s (LL q)]
/-- A closing on the left, first spin `q`. -/
def ltT (d u a s : ℕ) (c3 c5 : ℤ) (RL : ℕ → Code) (C R C1 : Code) (q : ℕ) : List Tm :=
  [tD c3 d u a C q, tE c3 d u a R q, .cj (Int.neg c5) d u a (rowsAt C1 d q) s (RL q)]
/-- A closing at a hard right end. -/
def hdT (d u a s : ℕ) (c3 c5 : ℤ) (LX : Code) (X P X1 : Code) : List Tm :=
  [tD c3 d u a X 0, tQ c3 d u a P 1, .cj (Int.neg c5) d u a (rowsAt X1 d 0) s LX]
/-- Two closings that meet, first spin `q`. -/
def mtT (d u a : ℕ) (C C' : Code) (q : ℕ) : List Tm := [tF 1 d u a C q, tF 1 d u a C' q]
/-- A chain that is one window. -/
def shT (c : ℤ) (d0 d u a : ℕ) (C X : Code) : List Tm :=
  [.pl (fun α => cond (Nat.ble d0 α) 1 0) 1 d u a C (fun α => α) 1 (fun _ => 0),
   .pl (fun α => cond (Nat.ble d0 α) 1 0) 1 (Nat.sub d d0) u a X (fun α => Nat.sub α d0) 1
       (fun _ => d0),
   .dg (fun α => cond (Nat.ble d0 α) 0 c) (Int.natAbs c) (fun α => α)]

section
variable {d0 d nb wt s wu su T : ℕ} {Rc Lc Uc : Code} {RR LL RL : ℕ → Code} {LX : Code}
    {E1 E2 : ℕ → Code}
variable (h0 : d0 ≤ d) (h1 : 1 ≤ nb) (t : Ten (2*d) nb wt s wu su T Rc Lc Uc)
    (e : Ends d0 d nb wt s wu su Rc Uc)
  (r : RowsL d0 d nb wt s wu su Rc Lc Uc RR LL RL LX E1 E2) (u a B : ℕ) {α β : ℕ}

theorem neg_cast (c : ℤ) : ((Int.neg c : ℤ):ℝ) = -(c:ℝ) := Int.cast_neg c

include r in
/-- `μ`: factor of the next level. -/
theorem lvT_sem {z : ℕ} {c0 c1 c2 c3 c5 : ℤ} {D u' v μ w : ℝ} {P P' R P1 R1 : Code}
    (g0 : (c0:ℝ) = D*2^B*w) (g1 : (c1:ℝ) = D*u') (g2 : (c2:ℝ) = D*v) (g3 : (c3:ℝ) = D)
    (g5 : (c5:ℝ)*(2^T*2^T) = D*μ) (hα : α < 2*d) (hβ : β < 2*d) {q t' : ℕ} (hq : q < 2)
    (ht : t' < 2) :
    (semT wt α β (lvT d0 d u a s z c0 c1 c2 c3 c5 RR LL P P' R P1 R1 q t') : ℝ)
    = D*2^B * (lfam h0 h1 t e).lvl u' v 1 (LFam.unZ z w)
      (bk d u a B P) (bk d u a B P') (bk d u a B R) (fun s t i j => μ * bk d u a B P1 s t i j)
      (fun s t i j => μ * bk d u a B R1 s t i j) q t' α β := by
  simp only [lvT, semT]
  push_cast
  have e1 := cP_sem h0 h1 t e r u a B P1 hα hβ (q := q) ht (Int.neg c5)
  have e2 := cQ_sem h0 h1 t e r u a B R1 hα hβ (t' := t') hq (Int.neg c5)
  have m1 : (lfam h0 h1 t e).cP (fun s t i j => μ * bk d u a B P1 s t i j) q t' α β
      = μ * (lfam h0 h1 t e).cP (bk d u a B P1) q t' α β := by
    simp only [LFam.cP, mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have m2 : (lfam h0 h1 t e).cQ (fun s t i j => μ * bk d u a B R1 s t i j) q t' α β
      = μ * (lfam h0 h1 t e).cQ (bk d u a B R1) q t' α β := by
    simp only [LFam.cQ, mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have m0 : ((tU (cond (Nat.beq (Nat.add q t') 0) c0 0) z).sem wt α β : ℝ)
      = D*2^B * LFam.unZ z w q t' α β := by
    rw [tU_sem, LFam.unZ, cond_beq]
    by_cases c : q = 0 ∧ t' = 0
    · rw [if_pos (show Nat.add q t' = 0 by rw [c.1, c.2])]
      by_cases c' : α = z ∧ β = z
      · rw [if_pos c', if_pos ⟨c, c'⟩, g0]
      · rw [if_neg c', if_neg (show ¬((q = 0 ∧ t' = 0) ∧ α = z ∧ β = z) from fun h => c' h.2),
            mul_zero]
    · rw [if_neg (show ¬ Nat.add q t' = 0 from fun h => c (by have : q+t' = 0 := h; omega)),
          if_neg (show ¬((q = 0 ∧ t' = 0) ∧ α = z ∧ β = z) from fun h => c h.1)]
      simp
  have e1' : ((Tm.cj (Int.neg c5) d u a (rowsAt P1 d (Nat.add (Nat.mul 2 q) t')) s (RR t')).sem wt α
      β : ℝ) = _ := e1
  have e2' : ((Tm.cj (Int.neg c5) d u a (rowsAt R1 d (Nat.add (Nat.mul 2 q) t')) s (LL q)).sem wt α
      β : ℝ) = _ := e2
  rw [m0, tP_sem h0 u a B P hα hβ, tP_sem h0 u a B P' hα hβ, tQ_sem h0 u a B R hβ, e1', e2',
      LFam.lvl, m1, m2, g1, g2, g3, neg_cast]
  have : ∀ X : ℝ, -(c5:ℝ) * (2^B*(2^T*2^T)) * X = -(D*μ) * 2^B * X := fun X => by rw [← g5]; ring
  rw [this, this]; ring

include r in
theorem rtT_sem {c3 c5 : ℤ} {D μ : ℝ} {C P C1 : Code} (g3 : (c3:ℝ) = D)
    (g5 : (c5:ℝ)*(2^T*2^T) = D*μ) (hα : α < 2*d) (hβ : β < 2*d) {q : ℕ} (hq : q < 2) :
    (semT wt α β (rtT d0 d u a s c3 c5 LL C P C1 q) : ℝ)
    = D*2^B * (lfam h0 h1 t e).lvR (ck d u a B C) (bk d u a B P)
    (fun s t i j => μ * ck d u a B C1 s t i j) q α β := by
  simp only [rtT, semT]
  push_cast
  have m2 : (lfam h0 h1 t e).cQ (fun s t i j => μ * ck d u a B C1 s t i j) q 0 α β
      = μ * (lfam h0 h1 t e).cQ (ck d u a B C1) q 0 α β := by
    simp only [LFam.cQ, mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [tC_sem h0 u a B C hβ, tP_sem h0 u a B P hα hβ, cQ_sem' h0 h1 t e r u a B C1 hα hβ hq,
      LFam.lvR, m2, g3, neg_cast]
  have : ∀ X : ℝ, -(c5:ℝ) * (2^B*(2^T*2^T)) * X = -(D*μ) * 2^B * X := fun X => by rw [← g5]; ring
  rw [this]; ring

include r in
theorem ltT_sem {c3 c5 : ℤ} {D μ : ℝ} {C R C1 : Code} (g3 : (c3:ℝ) = D)
    (g5 : (c5:ℝ)*(2^T*2^T) = D*μ) (hα : α < 2*d) (hβ : β < 2*d) {q : ℕ} (hq : q < 2) :
    (semT wt α β (ltT d u a s c3 c5 RL C R C1 q) : ℝ) = D*2^B * (lfam h0 h1 t e).lvL (ck d u a B C)
    (bk d u a B R) (fun s t i j => μ * ck d u a B C1 s t i j) q α β := by
  have hd : 0 < d := by omega
  simp only [ltT, semT]
  push_cast
  rw [tD_sem u a B C hd, tE_sem u a B R hd, cL_sem' h0 h1 t e r u a B C1 hα hβ hq, LFam.lvL, g3,
      neg_cast]
  have : ∀ X : ℝ, -(c5:ℝ) * (2^B*(2^T*2^T)) * X = -(D*μ) * 2^B * X := fun X => by rw [← g5]; ring
  rw [this]
  have m : ∀ (f : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℝ), ∑ p ∈ range d, ∑ q ∈ range d, μ * f p q * g p q
      = μ * ∑ p ∈ range d, ∑ q ∈ range d, f p q * g p q := fun f g => by
    simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [m]
  by_cases c : α/d = β/d
  · rw [if_pos c, if_pos c, if_pos c]; ring
  · rw [if_neg c, if_neg c, if_neg c]; ring

include r in
theorem hdT_sem {c3 c5 : ℤ} {D μ : ℝ} {X P X1 : Code} (g3 : (c3:ℝ) = D)
    (g5 : (c5:ℝ)*(2^T*2^T) = D*μ) (hα : α < 2*d) (hβ : β < 2*d) :
    (semT wt α β (hdT d u a s c3 c5 LX X P X1) : ℝ) = D*2^B * (lfam h0 h1 t e).lvX (ck d u a B X)
    (bk d u a B P) (fun s t i j => μ * ck d u a B X1 s t i j) α β := by
  have hd : 0 < d := by omega
  simp only [hdT, semT]
  push_cast
  rw [tD_sem u a B X hd, tQ_sem' u a B P hd, cX_sem h0 h1 t e r u a B X1 hα hβ, LFam.lvX, g3,
      neg_cast]
  have : ∀ X : ℝ, -(c5:ℝ) * (2^B*(2^T*2^T)) * X = -(D*μ) * 2^B * X := fun X => by rw [← g5]; ring
  rw [this]
  have m : ∀ (f : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℝ), ∑ p ∈ range d, ∑ q ∈ range d, μ * f p q * g p q
      = μ * ∑ p ∈ range d, ∑ q ∈ range d, f p q * g p q := fun f g => by
    simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [m]
  by_cases c : α/d = β/d
  · rw [if_pos c, if_pos c, if_pos c]; ring
  · rw [if_neg c, if_neg c, if_neg c]; ring

theorem mtT_sem {w : ℕ} {C C' : Code} (hβ : β < d) (q : ℕ) :
    (semT w α β (mtT d u a C C' q) : ℝ) = 2^B * (ck d u a B C q 0 α β + ck d u a B C' q 0 α β) := by
  simp only [mtT, semT]
  push_cast
  rw [tF_sem u a B C hβ, tF_sem u a B C' hβ]; push_cast; ring

/-- What the test for one window gives where it is needed. -/
theorem shT_sem {w : ℕ} (c : ℤ) {C X : Code} (hα : α < d) (hβ : β < d) (l1 : Ls d0 d α = 1)
    (l2 : Ls d0 d β = 1) :
    (semT w α β (shT c d0 d u a C X) : ℝ) = 2^B * (ck d u a B C 0 0 α β
    + ck d u a B X 0 0 (Rl d0 d α) (Rl d0 d β)) := by
  have a0 : d0 ≤ α := by
    by_contra c; rw [Ls_eq, if_neg (by omega)] at l1; exact absurd l1 (by norm_num)
  have b0 : d0 ≤ β := by
    by_contra c; rw [Ls_eq, if_neg (by omega)] at l2; exact absurd l2 (by norm_num)
  have e1 := pl_real u a B (w := w) (α := α) (β := β) (c := fun α => cond (Nat.ble d0 α) 1 0)
      (cb := 1) (D := d) (A := C) (f := fun α => α)
    (s := 1) (o := fun _ => 0) (P := True) (r := β) (fun _ => hβ) fun q hq => by simp [eq_comm]
  have e2 := pl_real u a B (w := w) (α := α) (β := β) (c := fun α => cond (Nat.ble d0 α) 1 0)
      (cb := 1) (D := d-d0) (A := X) (f := fun α => α-d0)
    (s := 1) (o := fun _ => d0) (P := True) (r := β-d0) (fun _ => by omega) fun q hq => by
      simp; omega
  have e3 : ((Tm.dg (fun α => cond (Nat.ble d0 α) 0 c) (Int.natAbs c) (fun α => α)).sem w α β : ℤ)
      = 0 := by
    show cond (Nat.ble d0 α) 0 c * _ = 0
    rw [ble_t a0]; simp
  simp only [shT, semT]
  push_cast
  have e2' :
      ((Tm.pl (fun α => cond (Nat.ble d0 α) 1 0) 1 (Nat.sub d d0) u a X (fun α => Nat.sub α d0) 1
      (fun _ => d0)).sem w α β : ℝ) = _ := e2
  rw [e1, e2', e3, if_pos trivial, if_pos trivial, ble_t a0, Rl_eq, if_pos a0, if_neg (by omega),
      Rl_eq, if_pos b0, if_neg (by omega)]
  simp only [ck, zero_mul, zero_add, cond_true]
  push_cast; ring
end

end Theory.KitaevGap.LCert
