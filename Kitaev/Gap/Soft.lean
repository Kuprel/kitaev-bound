import Mathlib

/-! Soft end of a chain, in any ring.
`L i`, `J i` are the site operators: involutions, `L i` anticommutes with `J i` and `L (i+1)` with
`J i`,
all other pairs commute; `l` is central and stands for `L (-1)`.  With `S c = L 0 ⋯ L (c-1)` and
`B (c+1) = (B c + (g - J c) S c) J c`, `B 0 = -l`: `B c ^ 2 = l ^ 2 + ∑_{k<c} h k` and `B c * S c +
S c * B c = -2 L (c-1)`.
So `(B + Λ S)^2 = l ^ 2 + ∑ h + Λ^2 - 2 Λ L` for every `Λ` that commutes with `B` and `S`.
`l = 1` gives the left end. The roles of `L` and `J` can be exchanged; then `l = 0` gives the right
end. -/

namespace Theory.KitaevGap.Soft

variable {R : Type*} [Ring R]

/-- The relations between the first `N` site operators. -/
structure Rel (N : ℕ) (g : R) (L J : ℕ → R) : Prop where
  gc : ∀ x, Commute g x
  LL : ∀ i < N, L i * L i = 1
  JJ : ∀ i < N, J i * J i = 1
  Lc : ∀ i < N, ∀ j < N, Commute (L i) (L j)
  Jc : ∀ i < N, ∀ j < N, Commute (J i) (J j)
  anti : ∀ i < N, L i * J i = -(J i * L i)
  anti' : ∀ i, i + 1 < N → L (i + 1) * J i = -(J i * L (i + 1))
  far : ∀ i < N, ∀ j < N, j ≠ i → j ≠ i + 1 → Commute (L j) (J i)

/-- `L (c-1)`, with `L (-1) = l`. -/
def Lm (l : R) (L : ℕ → R) : ℕ → R
  | 0 => l
  | c + 1 => L c

/-- `L 0 ⋯ L (c-1)`. -/
def S (L : ℕ → R) : ℕ → R
  | 0 => 1
  | c + 1 => S L c * L c

/-- `S (c-1)`, with `S (-1) = l`. -/
def Sm (l : R) (L : ℕ → R) : ℕ → R
  | 0 => l
  | c + 1 => S L c

def B (l g : R) (L J : ℕ → R) : ℕ → R
  | 0 => -l
  | c + 1 => (B l g L J c + (g - J c) * S L c) * J c

/-- The bond term `h k = (g - J k)^2 - 2 (g - J k) L (k-1)`. -/
def h (l g : R) (L J : ℕ → R) (k : ℕ) : R := (g - J k) * (g - J k) - 2 * ((g - J k) * Lm l L k)

variable {N : ℕ} {l g : R} {L J : ℕ → R}

theorem comm_S {x : R} (c : ℕ) (hx : ∀ i < c, Commute x (L i)) : Commute x (S L c) := by
  induction c with
  | zero => exact Commute.one_right x
  | succ c ih => exact (ih fun i hi => hx i (by omega)).mul_right (hx c (by omega))

theorem comm_B {x : R} (hl : Commute x l) (hg : Commute x g) (c : ℕ)
    (hL : ∀ i, i + 1 < c → Commute x (L i))
    (hJ : ∀ i < c, Commute x (J i)) : Commute x (B l g L J c) := by
  induction c with
  | zero => exact hl.neg_right
  | succ c ih =>
    exact ((ih (fun i hi => hL i (by omega)) fun i hi => hJ i (by omega)).add_right
      ((hg.sub_right (hJ c (by omega))).mul_right
        (comm_S c fun i hi => hL i (by omega)))).mul_right (hJ c (by omega))

theorem S_sq (r : Rel N g L J) (c : ℕ) (hc : c ≤ N) : S L c * S L c = 1 := by
  induction c with
  | zero => simp [S]
  | succ c ih =>
    have k : Commute (L c) (S L c) := comm_S c fun i hi => r.Lc c (by omega) i (by omega)
    calc S L c * L c * (S L c * L c) = S L c * (L c * S L c) * L c := by noncomm_ring
      _ = (S L c * S L c) * (L c * L c) := by rw [k.eq]; noncomm_ring
      _ = 1 := by rw [ih (by omega), r.LL c (by omega), one_mul]

theorem Sm_S (r : Rel N g L J) (c : ℕ) (hc : c ≤ N) :
    Sm l L c * S L c = Lm l L c ∧ S L c * Sm l L c = Lm l L c := by
  cases c with
  | zero => simp [S, Sm, Lm]
  | succ c =>
    have k : Commute (L c) (S L c) := comm_S c fun i hi => r.Lc c (by omega) i (by omega)
    have s := S_sq r c (by omega)
    refine ⟨?_, ?_⟩
    · change S L c * (S L c * L c) = L c
      rw [← mul_assoc, s, one_mul]
    · change S L c * L c * S L c = L c
      rw [mul_assoc, k.eq, ← mul_assoc, s, one_mul]

/-- Moving the next `L` through `B`. -/
theorem L_B (hl : ∀ x, Commute l x) (r : Rel N g L J) (c : ℕ) (hc : c < N) :
    L c * B l g L J c = (-B l g L J c - 2 * Sm l L c) * L c := by
  cases c with
  | zero => simp only [B, Sm]; rw [mul_neg, ← (hl (L 0)).eq]; noncomm_ring
  | succ c =>
    have a := r.anti' c hc
    have kB : Commute (L (c + 1)) (B l g L J c) := comm_B (hl _).symm (r.gc _).symm c
      (fun i hi => r.Lc _ hc i (by omega)) fun i hi => r.far i (by omega) _ hc (by omega) (by omega)
    have kS : Commute (L (c + 1)) (S L c) := comm_S c fun i hi => r.Lc _ hc i (by omega)
    have jS : Commute (J c) (S L c) := comm_S c fun i hi =>
      (r.far c (by omega) i (by omega) (by omega) (by omega)).symm
    have jj := r.JJ c (by omega)
    have kg := (r.gc (L (c + 1))).symm
    have e1 : L (c + 1) * (g - J c) = (g + J c) * L (c + 1) := by
      rw [mul_sub, a, kg.eq, add_mul]; abel
    have e2 : J c * S L c * J c = S L c := by rw [jS.eq, mul_assoc, jj, mul_one]
    change L (c + 1) * ((B l g L J c + (g - J c) * S L c) * J c) =
      (-((B l g L J c + (g - J c) * S L c) * J c) - 2 * S L c) * L (c + 1)
    calc L (c + 1) * ((B l g L J c + (g - J c) * S L c) * J c)
        = (L (c + 1) * B l g L J c + L (c + 1) * (g - J c) * S L c) * J c := by noncomm_ring
      _ = (B l g L J c + (g + J c) * S L c) * (L (c + 1) * J c) := by
          rw [kB.eq, e1, mul_assoc (g + J c), kS.eq]; noncomm_ring
      _ = (-((B l g L J c + (g - J c) * S L c) * J c) - 2 * (J c * S L c * J c)) * L (c + 1) := by
          rw [a]; noncomm_ring
      _ = _ := by rw [e2]

/-- The square and the anticommutator. -/
theorem main (hl : ∀ x, Commute l x) (r : Rel N g L J) (c : ℕ) (hc : c ≤ N) :
    B l g L J c * B l g L J c = l * l + ∑ k ∈ Finset.range c, h l g L J k ∧
      B l g L J c * S L c + S L c * B l g L J c = -(2 * Lm l L c) := by
  induction c with
  | zero => simp only [B, S, Lm, Finset.range_zero, Finset.sum_empty]; constructor <;> noncomm_ring
  | succ c ih =>
    obtain ⟨sq, ac⟩ := ih (by omega)
    have jB : Commute (J c) (B l g L J c) := comm_B (hl _).symm (r.gc _).symm c
      (fun i hi => (r.far c (by omega) i (by omega) (by omega) (by omega)).symm)
      fun i hi => r.Jc c (by omega) i (by omega)
    have jS : Commute (J c) (S L c) := comm_S c fun i hi =>
      (r.far c (by omega) i (by omega) (by omega) (by omega)).symm
    have jj := r.JJ c (by omega)
    have ss := S_sq r c (by omega)
    set b := B l g L J c with hb
    set s := S L c with hs
    set j := J c with hj
    set u := g - j with hu
    have ju : Commute j u := (r.gc j).symm.sub_right (Commute.refl j)
    have uB : Commute u b := (r.gc b).sub_left jB
    have uS : Commute u s := (r.gc s).sub_left jS
    have jA : Commute j (b + u * s) := jB.add_right (ju.mul_right jS)
    refine ⟨?_, ?_⟩
    · change (b + u * s) * j * ((b + u * s) * j) = _
      rw [Finset.sum_range_succ, ← add_assoc, ← sq]
      calc (b + u * s) * j * ((b + u * s) * j)
          = (b + u * s) * (j * (b + u * s)) * j := by noncomm_ring
        _ = (b + u * s) * (b + u * s) * (j * j) := by rw [jA.eq]; noncomm_ring
        _ = b * b + (b * u) * s + u * (s * b) + u * (s * u) * s := by rw [jj]; noncomm_ring
        _ = b * b + u * (b * s + s * b) + u * u * (s * s) := by
            rw [← uB.eq, ← uS.eq]; noncomm_ring
        _ = b * b + h l g L J c := by rw [ac, ss]; simp only [h, ← hj, ← hu]; noncomm_ring
    · have m := L_B hl r c (by omega)
      have a := r.anti c (by omega)
      have kS : Commute (L c) s := comm_S c fun i hi => r.Lc c (by omega) i (by omega)
      have kg := (r.gc (L c)).symm
      have sm := (Sm_S (l := l) r c (by omega)).2
      rw [← hb] at m
      rw [← hs] at sm
      rw [← hj] at a
      have e1 : L c * u = (g + j) * L c := by rw [hu, mul_sub, a, kg.eq, add_mul]; abel
      have gj : Commute (g + j) s := (r.gc s).add_left jS
      change (b + u * s) * j * (s * L c) + s * L c * ((b + u * s) * j) = -(2 * L c)
      have t1 : (b + u * s) * j * (s * L c) = (b * s + u) * (j * L c) := by
        calc (b + u * s) * j * (s * L c) = (b + u * s) * (j * s) * L c := by noncomm_ring
          _ = (b * s + u * (s * s)) * (j * L c) := by rw [jS.eq]; noncomm_ring
          _ = _ := by rw [ss, mul_one]
      have t2 : s * L c * ((b + u * s) * j) = (s * b + 2 * Lm l L c - (g + j)) * (j * L c) := by
        calc s * L c * ((b + u * s) * j) = s * (L c * b + L c * u * s) * j := by noncomm_ring
          _ = s * ((-b - 2 * Sm l L c) + (g + j) * s) * (L c * j) := by
              rw [m, e1, mul_assoc (g + j), kS.eq]; noncomm_ring
          _ = (s * b + 2 * (s * Sm l L c) - (s * (g + j)) * s) * (j * L c) := by
            rw [a]; noncomm_ring
          _ = _ := by rw [sm, ← gj.eq, mul_assoc (g + j), ss, mul_one]
      rw [t1, t2, ← add_mul]
      have t3 : b * s + u + (s * b + 2 * Lm l L c - (g + j)) = -(2 * j) := by
        have : b * s + u + (s * b + 2 * Lm l L c - (g + j)) =
            (b * s + s * b) + 2 * Lm l L c + (u - (g + j)) := by abel
        rw [this, ac, hu]; noncomm_ring
      rw [t3]
      calc -(2 * j) * (j * L c) = -(2 * ((j * j) * L c)) := by noncomm_ring
        _ = _ := by rw [jj, one_mul]

/-- **Soft end.** -/
theorem soft (hl : ∀ x, Commute l x) (r : Rel N g L J) (c : ℕ) (hc : c ≤ N) {Λ : R}
    (hB : Commute Λ (B l g L J c)) (hS : Commute Λ (S L c)) :
    (B l g L J c + Λ * S L c) * (B l g L J c + Λ * S L c) =
      l * l + ∑ k ∈ Finset.range c, h l g L J k + Λ * Λ - 2 * (Λ * Lm l L c) := by
  obtain ⟨sq, ac⟩ := main hl r c hc
  have ss := S_sq r c hc
  set b := B l g L J c
  set s := S L c
  calc (b + Λ * s) * (b + Λ * s)
      = b * b + (b * Λ) * s + Λ * (s * b) + Λ * (s * Λ) * s := by noncomm_ring
    _ = b * b + Λ * (b * s + s * b) + Λ * Λ * (s * s) := by rw [← hB.eq, ← hS.eq]; noncomm_ring
    _ = _ := by rw [ac, ss, sq]; noncomm_ring

end Theory.KitaevGap.Soft
