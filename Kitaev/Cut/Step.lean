import Kitaev.Cut.Tree

/-! One level of the table recursion. Contents are rounded to cells `[p/N,(p+1)/N]`,
decisions are rational points on the circle, every cell takes its worst case. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Theory.KitaevCut
open Finset
noncomputable section
namespace Form
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- Squared change of a point `(s,c)` on the circle. -/
def chd (s c : X → ℝ) (k : K) (x : X) : ℝ := (s x - s (F.σ k x))^2 + (c x - c (F.σ k x))^2

/-- A local bound for all nonnegative vectors. -/
def Low (V : X → ℝ) : Prop := ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → ∑ x, V x * ψ x ^ 2 ≤ F.E ψ

/-- A noise bound for a kernel. -/
def Noise (m : K → X → ℝ) (κ : X → ℝ) (γ : ℝ) : Prop :=
  ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → F.N m ψ ≤ ∑ x, κ x * ψ x ^ 2 + γ * F.E ψ

/-- Two decisions. The noise of the second one is only paid where the first one passes. -/
theorem two {sa ca sb cb κa κb V₀ V₁ V₂ : X → ℝ} {γa γb : ℝ} (pos : ∀ ψ, 0 ≤ F.E ψ)
    (a1 : ∀ x, sa x^2 + ca x^2 = 1) (a2 : ∀ x, 0 ≤ sa x) (a3 : ∀ x, 0 ≤ ca x)
    (b1 : ∀ x, sb x^2 + cb x^2 = 1) (b2 : ∀ x, 0 ≤ sb x) (b3 : ∀ x, 0 ≤ cb x) (γ0 : 0 ≤ γb)
    (na : F.Noise (F.chd sa ca) κa γa) (nb : F.Noise (F.chd sb cb) κb γb)
    (h₀ : F.Low V₀) (h₁ : F.Low V₁) (h₂ : F.Low V₂) {ψ : X → ℝ} (hψ : ∀ x, 0 ≤ ψ x) :
    ∑ x, (sa x^2 * V₀ x + ca x^2 * (sb x^2 * V₁ x + cb x^2 * V₂ x - κb x) - (1+γb) * κa x) * ψ x^2 ≤
      (1+γa) * (1+γb) * F.E ψ := by
  let s : Fin 3 → X → ℝ := ![sa, fun x => ca x * sb x, fun x => ca x * cb x]
  have hs : ∀ x, ∑ c, s c x ^ 2 = 1 := by
    intro x
    simp only [s, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination a1 x + ca x^2 * b1 x
  have g := F.glue s hs ![V₀, V₁, V₂] ψ (by
    intro c
    fin_cases c
    · exact h₀ _ fun x => mul_nonneg (a2 x) (hψ x)
    · exact h₁ _ fun x => mul_nonneg (mul_nonneg (a3 x) (b2 x)) (hψ x)
    · exact h₂ _ fun x => mul_nonneg (mul_nonneg (a3 x) (b3 x)) (hψ x))
  have hd : F.dist s = fun k x => F.chd sa ca k x + ca x * ca (F.σ k x) * F.chd sb cb k x := by
    ext k x
    simp only [dist, chd, s, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (ca x^2 - ca x * ca (F.σ k x)) * b1 x +
      (ca (F.σ k x)^2 - ca x * ca (F.σ k x)) * b1 (F.σ k x)
  rw [hd, N_add, N_move] at g
  have cψ : ∀ x, 0 ≤ ca x * ψ x := fun x => mul_nonneg (a3 x) (hψ x)
  have o := F.one_le ![sa, ca] 1 (by intro x; simpa [Fin.sum_univ_two] using a1 x) pos 1 ψ
  have hd2 : F.dist ![sa, ca] = F.chd sa ca := by
    ext k x; simp [dist, chd, Fin.sum_univ_two]
  rw [hd2] at o
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_pow, one_mul] at o
  have na' := na ψ hψ
  have nb' := nb _ cψ
  have t : F.E (fun x => ca x * ψ x) ≤ (1+γa) * F.E ψ + ∑ x, κa x * ψ x ^ 2 := by linarith
  have t2 := mul_le_mul_of_nonneg_left t γ0
  have e : ∑ x, (sa x^2 * V₀ x + ca x^2 * (sb x^2 * V₁ x + cb x^2 * V₂ x - κb x) - (1+γb) * κa x) * ψ x^2 =
      ∑ x, (∑ c, s c x ^ 2 * (![V₀, V₁, V₂] : Fin 3 → X → ℝ) c x) * ψ x ^ 2 -
        ∑ x, κb x * (ca x * ψ x)^2 - (1+γb) * ∑ x, κa x * ψ x ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [s, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e]; linarith

end Form

/-! ### The rational decision -/

def mD (u : ℝ) : ℝ := (12/5-2/5*u)^2 + (1+u)^2
def mS (u : ℝ) : ℝ := 2*(1+u)*(12/5-2/5*u) / mD u
def mC (u : ℝ) : ℝ := ((12/5-2/5*u)^2 - (1+u)^2) / mD u
def clip (u : ℝ) : ℝ := max (-1) (min 1 u)

theorem mD_ge (u : ℝ) : 6.7586 ≤ mD u := by rw [mD]; nlinarith [sq_nonneg (u+1/29)]
theorem mD_pos (u : ℝ) : 0 < mD u := by linarith [mD_ge u]

theorem m_circle (u : ℝ) : mS u^2 + mC u^2 = 1 := by
  have := (mD_pos u).ne'
  rw [mS, mC, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), mD]; ring

theorem m_chord (u v : ℝ) : (mS u - mS v)^2 + (mC u - mC v)^2 ≤ 0.6866 * (u-v)^2 := by
  have hu := (mD_pos u).ne'
  have hv := (mD_pos v).ne'
  have e : (mS u - mS v)^2 + (mC u - mC v)^2 = 31.36 * (u-v)^2 / (mD u * mD v) := by
    rw [mS, mS, mC, mC, div_sub_div _ _ hu hv, div_sub_div _ _ hu hv, div_pow, div_pow, ← add_div,
      div_eq_div_iff (by positivity) (by positivity)]
    simp only [mD]; ring
  rw [e, div_le_iff₀ (mul_pos (mD_pos u) (mD_pos v))]
  have : 6.7586 * 6.7586 ≤ mD u * mD v := mul_le_mul (mD_ge u) (mD_ge v) (by norm_num) (mD_pos u).le
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (u-v)), sq_nonneg (u-v)]

theorem clip_mem (u : ℝ) : -1 ≤ clip u ∧ clip u ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
theorem clip_mono {u v : ℝ} (h : u ≤ v) : clip u ≤ clip v := max_le_max_left _ (min_le_min_left _ h)
theorem clip_lip (u v : ℝ) : (clip u - clip v)^2 ≤ (u-v)^2 := by
  apply sq_le_sq.2
  rw [clip, clip, max_comm (-1), max_comm (-1)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have := abs_min_sub_min_le_max 1 u 1 v
  simpa using this

theorem mS_nonneg {u : ℝ} (h : -1 ≤ u ∧ u ≤ 1) : 0 ≤ mS u :=
  div_nonneg (mul_nonneg (by linarith [h.1]) (by linarith [h.2])) (mD_pos u).le
theorem mC_nonneg {u : ℝ} (h : -1 ≤ u ∧ u ≤ 1) : 0 ≤ mC u :=
  div_nonneg (by nlinarith [h.1, h.2]) (mD_pos u).le

theorem mS_mono {u v : ℝ} (hu : -1 ≤ u) (hv : v ≤ 1) (h : u ≤ v) : mS u ≤ mS v := by
  rw [mS, mS, div_le_div_iff₀ (mD_pos u) (mD_pos v)]
  have k : 2*(1+v)*(12/5-2/5*v)*mD u - 2*(1+u)*(12/5-2/5*u)*mD v =
      2*(14/5)*(v-u)*((12/5-2/5*u)*(12/5-2/5*v)-(1+u)*(1+v)) := by simp only [mD]; ring
  have p : 0 ≤ (12/5-2/5*u)*(12/5-2/5*v)-(1+u)*(1+v) := by
    have a : 1+u ≤ 12/5-2/5*u := by linarith
    have b : 1+v ≤ 12/5-2/5*v := by linarith
    have := mul_le_mul a b (by linarith) (by linarith : (0:ℝ) ≤ 12/5-2/5*u)
    linarith
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ v-u) p]

/-- Weight of the outer pair as a function of the coordinate. -/
def sq (w z : ℝ) : ℝ := mS (clip (z/w))^2

theorem sq_mono {w z y : ℝ} (hw : 0 < w) (h : z ≤ y) : sq w z ≤ sq w y := by
  have k := clip_mono (div_le_div_of_nonneg_right h hw.le)
  exact pow_le_pow_left₀ (mS_nonneg (clip_mem _)) (mS_mono (clip_mem _).1 (clip_mem _).2 k) 2

theorem crd_mono {o i o' i' : ℝ} (ho : o' ≤ o) (hi : i ≤ i') : Tail.crd o i ≤ Tail.crd o' i' := by
  rw [Tail.crd, Tail.crd]
  rcases le_total ((o'+i')/2) 0 with h | h
  · rw [max_eq_right h]; linarith [le_max_right ((o+i)/2) 0]
  · rw [max_eq_left h]; linarith [le_max_left ((o+i)/2) 0]

section
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

theorem dec_noise {o i κo κi : X → ℝ} {γ w : ℝ} (hw : 0 < w)
    (hd : ∀ k x, o x = o (F.σ k x) ∨ i x = i (F.σ k x))
    (ho : F.Noise (F.var o) κo γ) (hi : F.Noise (F.var i) κi γ) :
    F.Noise (F.chd (fun x => mS (clip (Tail.crd (o x) (i x) / w))) fun x => mC (clip (Tail.crd (o x) (i x) / w)))
      (fun x => 0.6866/w^2 * (κi x + κo x / 4)) (0.6866/w^2 * (5/4) * γ) := by
  intro ψ hψ
  have m := F.N_mono (m := F.chd (fun x => mS (clip (Tail.crd (o x) (i x) / w)))
      fun x => mC (clip (Tail.crd (o x) (i x) / w)))
    (m' := fun k x => 0.6866/w^2 * (F.var i k x + 1/4 * F.var o k x)) (by
      intro k x
      have c := Tail.crd_change (hd k x)
      have l := clip_lip (Tail.crd (o x) (i x) / w) (Tail.crd (o (F.σ k x)) (i (F.σ k x)) / w)
      rw [← sub_div, div_pow] at l
      refine (m_chord _ _).trans ?_
      have : 0.6866 * (clip (Tail.crd (o x) (i x) / w) - clip (Tail.crd (o (F.σ k x)) (i (F.σ k x)) / w))^2 ≤
          0.6866 * (((i x - i (F.σ k x))^2 + (o x - o (F.σ k x))^2/4)/w^2) := by
        apply mul_le_mul_of_nonneg_left (l.trans (div_le_div_of_nonneg_right c (by positivity))) (by norm_num)
      refine this.trans (le_of_eq ?_)
      simp only [Form.var]; ring) hψ
  rw [F.N_smul, F.N_add, F.N_smul] at m
  have h1 := ho ψ hψ
  have h2 := hi ψ hψ
  have := mul_le_mul_of_nonneg_left (by linarith : F.N (F.var i) ψ + 1/4 * F.N (F.var o) ψ ≤
    ∑ x, κi x * ψ x^2 + 1/4 * ∑ x, κo x * ψ x^2 + 5/4 * (γ * F.E ψ)) (by positivity : 0 ≤ 0.6866/w^2)
  refine m.trans (this.trans (le_of_eq ?_))
  rw [mul_add, mul_sum, ← sum_add_distrib, mul_sum]
  congr 1
  · exact sum_congr rfl fun x _ => by ring
  · ring

end

/-! ### Cells -/

def cell (N : ℕ) (y : ℝ) : ℕ := min ⌊(N:ℝ)*y⌋₊ (N-1)

theorem cell_lt {N : ℕ} (hN : 0 < N) (y : ℝ) : cell N y < N :=
  lt_of_le_of_lt (min_le_right _ _) (by omega)

theorem cell_le {N : ℕ} {y : ℝ} (h : 0 ≤ y) : (cell N y : ℝ) ≤ N*y :=
  le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by positivity))

theorem le_cell {N : ℕ} (hN : 0 < N) {y : ℝ} (h1 : y ≤ 1) : (N:ℝ)*y ≤ cell N y + 1 := by
  rcases min_cases ⌊(N:ℝ)*y⌋₊ (N-1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [cell, e]
  · exact (Nat.lt_floor_add_one _).le
  · have : ((N-1 : ℕ):ℝ) + 1 = N := by exact_mod_cast Nat.succ_pred_eq_of_pos hN
    rw [this]; nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]

/-- The cell of a mean. -/
theorem cell_mean {N : ℕ} (hN : 0 < N) {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    cell N ((a+b)/2) = (cell N a + cell N b)/2 ∨ cell N ((a+b)/2) = (cell N a + cell N b + 1)/2 := by
  have la := cell_le (N := N) a0
  have lb := cell_le (N := N) b0
  have ha := cell_lt hN a
  have hb := cell_lt hN b
  have lo : (cell N a + cell N b)/2 ≤ cell N ((a+b)/2) := by
    refine le_min (Nat.le_floor ?_) (by omega)
    have : (((cell N a + cell N b)/2 : ℕ):ℝ) ≤ ((cell N a + cell N b : ℕ):ℝ)/2 := Nat.cast_div_le
    push_cast at this ⊢; linarith
  have up : cell N ((a+b)/2) ≤ (cell N a + cell N b + 1)/2 := by
    by_contra h
    rw [not_le] at h
    have h2 : cell N a + cell N b + 2 ≤ 2 * cell N ((a+b)/2) := by omega
    have h3 := cell_le (N := N) (by linarith : 0 ≤ (a+b)/2)
    have ua := le_cell hN a1
    have ub := le_cell hN b1
    have h4 : (cell N a:ℝ) + cell N b + 2 ≤ 2 * cell N ((a+b)/2) := by exact_mod_cast h2
    have ea : (N:ℝ)*a = cell N a + 1 := by linarith
    have eb : (N:ℝ)*b = cell N b + 1 := by linarith
    have fa : cell N a = N - 1 := by
      have : ⌊(N:ℝ)*a⌋₊ = cell N a + 1 := by rw [ea]; exact_mod_cast Nat.floor_natCast (cell N a + 1)
      have k : cell N a = min ⌊(N:ℝ)*a⌋₊ (N-1) := rfl
      omega
    have fb : cell N b = N - 1 := by
      have : ⌊(N:ℝ)*b⌋₊ = cell N b + 1 := by rw [eb]; exact_mod_cast Nat.floor_natCast (cell N b + 1)
      have k : cell N b = min ⌊(N:ℝ)*b⌋₊ (N-1) := rfl
      omega
    have := cell_lt hN ((a+b)/2)
    omega
  omega

/-- A linear function of the weight is at least its smaller end value. -/
theorem between {S lo hi a b d : ℝ} (h1 : lo ≤ S) (h2 : S ≤ hi) (p : d ≤ lo*a + (1-lo)*b)
    (q : d ≤ hi*a + (1-hi)*b) : d ≤ S*a + (1-S)*b := by
  rcases le_total a b with h | h
  · nlinarith [mul_nonneg (by linarith : 0 ≤ hi-S) (by linarith : 0 ≤ b-a)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ S-lo) (by linarith : 0 ≤ a-b)]

section
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- **One level of the table recursion.** `lo`,`hi` bound the weight on a pair of cells. -/
theorem table_step {N : ℕ} (hN : 0 < N) (pos : ∀ ψ, 0 ≤ F.E ψ) {l₁ l₂ r₁ r₂ : X → ℝ}
    (mem : ∀ y ∈ [l₁, l₂, r₁, r₂], ∀ x, 0 ≤ y x ∧ y x ≤ 1)
    (dl : ∀ k x, l₁ x = l₁ (F.σ k x) ∨ l₂ x = l₂ (F.σ k x))
    (dr : ∀ k x, r₂ x = r₂ (F.σ k x) ∨ r₁ x = r₁ (F.σ k x)) {κ : ℕ → ℝ} {γ tL wL tR wR : ℝ}
    (γ0 : 0 ≤ γ) (hL : 0 < wL) (hR : 0 < wR)
    (hn : ∀ y ∈ [l₁, l₂, r₁, r₂], F.Noise (F.var y) (fun x => κ (cell N (y x))) γ)
    {V W V' loL hiL loR hiR : ℕ → ℕ → ℝ}
    (hA : F.Low fun x => V (cell N (l₁ x)) (cell N (l₂ x)))
    (hC : F.Low fun x => V (cell N (r₁ x)) (cell N (r₂ x)))
    (hB : F.Low fun x => V (cell N (l₂ x)) (cell N (r₁ x)))
    (bl : ∀ p < N, ∀ s < N, loL p s ≤ sq wL (Tail.crd (tL-p/N) (tL-(s+1)/N)) ∧
      sq wL (Tail.crd (tL-(p+1)/N) (tL-s/N)) ≤ hiL p s)
    (br : ∀ p < N, ∀ s < N, loR p s ≤ sq wR (Tail.crd ((s+1)/N-tR) (p/N-tR)) ∧
      sq wR (Tail.crd (s/N-tR) ((p+1)/N-tR)) ≤ hiR p s)
    (cR : ∀ p < N, ∀ s < N, ∀ m < N, m = (p+s)/2 ∨ m = (p+s+1)/2 → ∀ q < N,
      W q m ≤ loR p s * V p s + (1-loR p s) * V q p - 0.6866/wR^2 * (κ p + κ s / 4) ∧
      W q m ≤ hiR p s * V p s + (1-hiR p s) * V q p - 0.6866/wR^2 * (κ p + κ s / 4))
    (cL : ∀ p < N, ∀ s < N, ∀ m < N, m = (p+s)/2 ∨ m = (p+s+1)/2 → ∀ q < N,
      (1+0.6866/wL^2*(5/4)*γ) * (1+0.6866/wR^2*(5/4)*γ) * V' m q ≤ loL p s * V p s + (1-loL p s) * W s q -
        (1+0.6866/wR^2*(5/4)*γ) * (0.6866/wL^2 * (κ s + κ p / 4)) ∧
      (1+0.6866/wL^2*(5/4)*γ) * (1+0.6866/wR^2*(5/4)*γ) * V' m q ≤ hiL p s * V p s + (1-hiL p s) * W s q -
        (1+0.6866/wR^2*(5/4)*γ) * (0.6866/wL^2 * (κ s + κ p / 4))) :
    F.Low fun x => V' (cell N ((l₁ x + l₂ x)/2)) (cell N ((r₁ x + r₂ x)/2)) := by
  intro ψ hψ
  have NR : (0:ℝ) < N := by exact_mod_cast hN
  have v1 : ∀ y : X → ℝ, F.var (fun x => tL - y x) = F.var y := fun y => by
    ext k x; simp only [Form.var]; ring
  have v2 : ∀ y : X → ℝ, F.var (fun x => y x - tR) = F.var y := fun y => by
    ext k x; simp only [Form.var]; ring
  have nl := dec_noise F (o := fun x => tL - l₁ x) (i := fun x => tL - l₂ x) hL (fun k x => by
    rcases dl k x with h | h
    · exact Or.inl (by rw [← h])
    · exact Or.inr (by rw [← h])) (by rw [v1]; exact hn _ (by simp)) (by rw [v1]; exact hn _ (by simp))
  have nr := dec_noise F (o := fun x => r₂ x - tR) (i := fun x => r₁ x - tR) hR (fun k x => by
    rcases dr k x with h | h
    · exact Or.inl (by rw [← h])
    · exact Or.inr (by rw [← h])) (by rw [v2]; exact hn _ (by simp)) (by rw [v2]; exact hn _ (by simp))
  have t := F.two pos (fun x => m_circle _) (fun x => mS_nonneg (clip_mem _)) (fun x => mC_nonneg (clip_mem _))
    (fun x => m_circle _) (fun x => mS_nonneg (clip_mem _)) (fun x => mC_nonneg (clip_mem _))
    (by positivity) nl nr hA hC hB hψ
  have G0 : 0 < (1+0.6866/wL^2*(5/4)*γ) * (1+0.6866/wR^2*(5/4)*γ) := by positivity
  refine le_of_mul_le_mul_left (le_trans ?_ t) G0
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have m1 := mem l₁ (by simp) x
  have m2 := mem l₂ (by simp) x
  have m3 := mem r₁ (by simp) x
  have m4 := mem r₂ (by simp) x
  have dn : ∀ y : ℝ, 0 ≤ y → (cell N y:ℝ)/N ≤ y := fun y h => by
    rw [div_le_iff₀ NR]; linarith [cell_le (N := N) h]
  have un : ∀ y : ℝ, y ≤ 1 → y ≤ ((cell N y:ℝ)+1)/N := fun y h => by
    rw [le_div_iff₀ NR]; linarith [le_cell hN h]
  have k1 := cell_lt hN (l₁ x)
  have k2 := cell_lt hN (l₂ x)
  have k3 := cell_lt hN (r₁ x)
  have k4 := cell_lt hN (r₂ x)
  have hm := cR _ k3 _ k4 _ (cell_lt hN ((r₁ x + r₂ x)/2)) (cell_mean hN m3.1 m3.2 m4.1 m4.2) _ k2
  have hv := cL _ k1 _ k2 _ (cell_lt hN ((l₁ x + l₂ x)/2)) (cell_mean hN m1.1 m1.2 m2.1 m2.2) _
    (cell_lt hN ((r₁ x + r₂ x)/2))
  have sL1 := (bl _ k1 _ k2).1.trans (sq_mono hL (crd_mono (o := tL - (cell N (l₁ x):ℝ)/N) (o' := tL - l₁ x)
    (i := tL - ((cell N (l₂ x):ℝ)+1)/N) (i' := tL - l₂ x) (by linarith [dn _ m1.1]) (by linarith [un _ m2.2])))
  have sL2 := (sq_mono hL (crd_mono (o := tL - l₁ x) (o' := tL - ((cell N (l₁ x):ℝ)+1)/N)
    (i := tL - l₂ x) (i' := tL - (cell N (l₂ x):ℝ)/N) (by linarith [un _ m1.2]) (by linarith [dn _ m2.1]))).trans
      (bl _ k1 _ k2).2
  have sR1 := (br _ k3 _ k4).1.trans (sq_mono hR (crd_mono (o := ((cell N (r₂ x):ℝ)+1)/N - tR) (o' := r₂ x - tR)
    (i := (cell N (r₁ x):ℝ)/N - tR) (i' := r₁ x - tR) (by linarith [un _ m4.2]) (by linarith [dn _ m3.1])))
  have sR2 := (sq_mono hR (crd_mono (o := r₂ x - tR) (o' := (cell N (r₂ x):ℝ)/N - tR)
    (i := r₁ x - tR) (i' := ((cell N (r₁ x):ℝ)+1)/N - tR) (by linarith [dn _ m4.1]) (by linarith [un _ m3.2]))).trans
      (br _ k3 _ k4).2
  have cs : ∀ u, mC u^2 = 1 - mS u^2 := fun u => by linarith [m_circle u]
  simp only [sq] at sL1 sL2 sR1 sR2
  rw [cs, cs]
  set A := mS (clip (Tail.crd (tL - l₁ x) (tL - l₂ x) / wL))^2 with hA'
  set B := mS (clip (Tail.crd (r₂ x - tR) (r₁ x - tR) / wR))^2 with hB'
  have A1 : A ≤ 1 := by
    have := m_circle (clip (Tail.crd (tL - l₁ x) (tL - l₂ x) / wL))
    nlinarith [sq_nonneg (mC (clip (Tail.crd (tL - l₁ x) (tL - l₂ x) / wL)))]
  have w1 := between sR1 sR2 (add_le_of_le_sub_right hm.1) (add_le_of_le_sub_right hm.2)
  have v3 := between sL1 sL2 (add_le_of_le_sub_right hv.1) (add_le_of_le_sub_right hv.2)
  have := mul_le_mul_of_nonneg_left (le_sub_right_of_add_le w1) (by linarith : 0 ≤ 1-A)
  linarith

end
end
end Theory.KitaevCut
