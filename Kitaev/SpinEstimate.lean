import Kitaev.SpinModel

/-!
# A uniform error estimate for the spin charge

Keep the linear terms at both ends. Cutting a single link deletes only
one term of weight α. Its bracket sees only two linear terms and the two
neighboring links. Each pair has norm at most √2 unless the two neighboring
links overlap. The four-term estimate handles that case on three sites.

A Pauli string ending in Y reverses the sign of the severed charge and
commutes with the link. Averaging the two conjugate Hamiltonians cancels
the linear term. This yields a one-sided estimate at each cut and a
uniform error of √2 α / N per site on a ring.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli
open Matrix Filter Set ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
  KitaevBound KitaevLimit KitaevBlock
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {L k m n : ℕ}

private theorem edge_split (α : ℝ) (i j : Fin L) :
    edge α i j = (1-α) • b i + α • edge 1 i j := by
  rw [edge, edge, Complex.ofReal_one, sub_self, zero_smul, zero_add, mul_one,
    ← Complex.coe_smul (1-α), ← Complex.coe_smul α, smul_smul, mul_comm Complex.I]
  push_cast
  rfl

private theorem cube_norm (i j : Fin L) : ‖edge 1 i j‖ ≤ 1 := by
  have h (k : Fin L) := involution_norm (b_herm k) (b_sq k)
  have h' := involution_norm (c_herm i) (c_sq i)
  rw [edge, Complex.ofReal_one, sub_self, zero_smul, zero_add, mul_one, norm_smul,
    Complex.norm_I, one_mul]
  refine (norm_mul_le _ _).trans ?_
  rw [h', mul_one]
  exact (norm_mul_le _ _).trans (by rw [h, h, one_mul])

private def severed (α : ℝ) (x : Fin (k+1)) : Register (k+1) :=
  ∑ i : Fin (k+1), ((1-α) • b i + if i = Fin.last k ∨ i = x then 0
    else α • edge 1 i (i+1))

private theorem edge_bond [NeZero L] (x : Fin L) :
    edge 1 x (x+1) = b x * bond x := by
  rw [edge, Complex.ofReal_one, sub_self, zero_smul, zero_add, mul_one,
    bond, mul_smul_comm, mul_assoc]

private theorem link_sq [NeZero L] (h : 2 ≤ L) (x : Fin L) :
    edge 1 x (x+1) * edge 1 x (x+1) = 1 := by
  have e : b x * bond x = bond x * b x := by
    rw [bond, mul_smul_comm, smul_mul_assoc, comm_two (b_anti (succ_ne h x).symm) (bc_anti x x)]
  rw [edge_bond, mul_assoc, ← mul_assoc (bond x), ← e, mul_assoc, bond_sq, mul_one, b_sq]

private theorem norm_sq_herm {A : Register L} (h : Aᴴ = A) : ‖A‖^2 = ‖A * A‖ := by
  have e := CStarRing.norm_star_mul_self (x := A)
  rw [star_eq_conjTranspose, h] at e
  nlinarith

private theorem norm_pair {A B : Register L} (ha : Aᴴ = A) (hb : Bᴴ = B)
    (sa : A * A = 1) (sb : B * B = 1) (ab : A * B = -(B * A)) :
    ‖A+B‖ ≤ Real.sqrt 2 := by
  have h : (A+B)ᴴ = A+B := by rw [conjTranspose_add, ha, hb]
  have hh := norm_sq_herm h
  rw [mul_add, add_mul, add_mul, sa, sb, ab, add_assoc, ← add_assoc (B*A),
    add_neg_cancel, zero_add, ← two_smul ℝ, norm_smul, norm_one, Real.norm_of_nonneg (by norm_num)] at hh
  exact Real.le_sqrt_of_sq_le (by linarith)

private theorem sympair {A B : Register L} (ha : Aᴴ = A) (hb : Bᴴ = B)
    (sa : A*A = 1) (sb : B*B = 1) (ab : A*B = B*A) :
    (A*B)ᴴ = A*B ∧ A*B*(A*B) = 1 := by
  constructor
  · rw [conjTranspose_mul, ha, hb, ab]
  · rw [mul_assoc, ← mul_assoc B, ← ab, mul_assoc, sb, mul_one, sa]

/-- On a three-site ring the two neighboring links commute. The three cross
products in the square anticommute in pairs. -/
private theorem norm_four {A B C D : Register L}
    (ha : Aᴴ = A) (hb : Bᴴ = B) (hc : Cᴴ = C) (hd : Dᴴ = D)
    (sa : A*A = 1) (sb : B*B = 1) (sc : C*C = 1) (sd : D*D = 1)
    (ab : A*B = -(B*A)) (ad : A*D = -(D*A)) (bc : B*C = -(C*B))
    (ac : A*C = C*A) (bd : B*D = D*B) (cd : C*D = D*C) :
    ‖A+B+(C+D)‖ ≤ 2 * Real.sqrt 2 := by
  obtain ⟨h₁, s₁⟩ := sympair ha hc sa sc ac
  obtain ⟨h₂, s₂⟩ := sympair hb hd sb sd bd
  obtain ⟨h₃, s₃⟩ := sympair hc hd sc sd cd
  have anti₁ : A*C*(B*D) = -(B*D*(A*C)) := by
    calc
      _ = -(A*B*(C*D)) := by rw [mul_assoc, ← mul_assoc C, show C*B = -(B*C) by rw [bc, neg_neg]]; noncomm_ring
      _ = B*A*(D*C) := by rw [ab, cd]; noncomm_ring
      _ = _ := by rw [mul_assoc, ← mul_assoc A, ad]; noncomm_ring
  have anti₂ : A*C*(C*D) = -(C*D*(A*C)) := by
    calc
      _ = A*D := by rw [mul_assoc, ← mul_assoc C, sc, one_mul]
      _ = _ := by rw [cd, ac, mul_assoc D, ← mul_assoc C, sc, one_mul, ad]
  have anti₃ : B*D*(C*D) = -(C*D*(B*D)) := by
    calc
      _ = B*C := by rw [cd, mul_assoc, ← mul_assoc D, sd, one_mul]
      _ = _ := by rw [bd, mul_assoc C, ← mul_assoc D, sd, one_mul, bc]
  let W := A*C + B*D + C*D
  have hw : Wᴴ = W := by simp only [W, conjTranspose_add, h₁, h₂, h₃]
  have ww : W*W = (3 : ℝ) • (1 : Register L) := by
    rw [show (3:ℝ) = 1+1+1 by norm_num, add_smul, add_smul, one_smul]
    unfold W
    simp only [mul_add, add_mul, s₁, s₂, s₃, anti₁, anti₂, anti₃]
    abel
  have nw := norm_sq_herm hw
  rw [ww, norm_smul, norm_one, Real.norm_of_nonneg (by norm_num)] at nw
  have ht : ‖W‖ ≤ 2 := by nlinarith
  have hh : (A+B+(C+D))ᴴ = A+B+(C+D) := by simp only [conjTranspose_add, ha, hb, hc, hd]
  have sq : (A+B+(C+D))*(A+B+(C+D)) =
      (4:ℝ) • (1 : Register L) + (2:ℝ) • W := by
    rw [show (4:ℝ) = 2+2 by norm_num, add_smul, two_smul, two_smul]
    unfold W
    simp only [mul_add, add_mul, sa, sb, sc, sd, ab, ad, bc, ← ac, ← bd, ← cd]
    abel
  have t := norm_sq_herm hh
  rw [sq] at t
  have nw' := t.trans_le (norm_add_le _ _)
  rw [norm_smul, norm_smul, norm_one, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by norm_num)] at nw'
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]

private def localLink (k : ℕ) (x i : Fin (k+1)) : Register (k+1) :=
   if i = Fin.last k ∨ i = x then 0 else edge 1 i (i+1)

private def leftLink (k : ℕ) (x : Fin (k+1)) := localLink k x (x-1)

private def rightLink (k : ℕ) (x : Fin (k+1)) :=
  if x+1 = x-1 then 0 else localLink k x (x+1)

private theorem bracket_local (α : ℝ) (hk : 2 ≤ k+1) (x : Fin (k+1)) :
    bracket (severed α x) (edge 1 x (x+1)) =
      bracket ((1-α) • (b x + b (x+1)) + α • (leftLink k x + rightLink k x)) (edge 1 x (x+1)) := by
  let V := edge 1 x (x+1)
  have nx := succ_ne hk x
  have bl (i : Fin (k+1)) : bracket (b i) V =
      (if i = x then bracket (b x) V else 0) +
      (if i = x+1 then bracket (b (x+1)) V else 0) := by
    by_cases h : i = x
    · subst i; simp [nx.symm]
    by_cases h' : i = x+1
    · subst i; simp [nx]
    rw [if_neg h, if_neg h', zero_add]
    exact bracket_zero (anti_edge 1 (b_anti h) (b_anti h') (bc_anti _ _))
  have bc (i : Fin (k+1)) : bracket (localLink k x i) V =
      (if i = x-1 then bracket (leftLink k x) V else 0) +
      (if i = x+1 then bracket (rightLink k x) V else 0) := by
    by_cases h : i = x-1
    · subst i
      rw [if_pos rfl, leftLink]
      split
      next ht =>
        rw [rightLink, if_pos ht.symm]; simp [bracket]
      · rw [add_zero]
    rw [if_neg h, zero_add]
    by_cases h' : i = x+1
    · subst i
      simp [rightLink, h]
    rw [if_neg h', localLink]
    split
    · simp [bracket]
    next hh =>
      have hi : i ≠ x := fun e => hh (.inr e)
      have hj : i+1 ≠ x := fun e => h (eq_sub_of_add_eq e)
      exact edge_far 1 hi h' hj (fun e => hi (add_right_cancel e))
  have sev : severed α x =
      (1-α) • ∑ i, b (L := k+1) i + α • ∑ i, localLink k x i := by
    rw [severed, Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
    simp [localLink, smul_ite]
  have bsum (f : Fin (k+1) → Register (k+1)) :
      bracket (∑ i, f i) V = ∑ i, bracket (f i) V := by
    simp only [bracket, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
  change bracket _ V = bracket _ V
  rw [sev, bracket_add, bracket_scale, bracket_scale, bsum, bsum]
  rw [Finset.sum_congr rfl (fun i _ => bl i), Finset.sum_congr rfl (fun i _ => bc i)]
  simp [Finset.sum_add_distrib, bracket_add, bracket_scale]

private theorem link_left [NeZero L] (hL : 2 ≤ L) (i : Fin L) :
    b (i+1) * edge 1 i (i+1) = edge 1 i (i+1) * b (i+1) := by
  rw [edge, Complex.ofReal_one, sub_self, zero_smul, zero_add, mul_one,
    mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc, b_anti (succ_ne hL i),
    neg_mul, neg_mul, mul_assoc (b i), b_sq, mul_one]
  rw [mul_assoc, cb_anti, mul_neg, ← mul_assoc, mul_assoc (b i), b_sq, mul_one]

private theorem link_right [NeZero L] (hL : 2 ≤ L) (i : Fin L) :
    b i * edge 1 i (i+1) = edge 1 i (i+1) * b i := by
  have e : b i * bond i = bond i * b i := by
    rw [bond, mul_smul_comm, smul_mul_assoc, comm_two (b_anti (succ_ne hL i).symm) (bc_anti i i)]
  rw [edge_bond, ← mul_assoc, mul_assoc _ (bond i), ← e, ← mul_assoc]

private theorem link_pair [NeZero L] (hL : 2 ≤ L) {i j : Fin L}
    (h : j+1=i) (h' : i+1≠j) : edge 1 i (i+1)*edge 1 j (j+1) =
    edge 1 j (j+1)*edge 1 i (i+1) := by
  have hh : edge 1 j (j+1) * bond i = bond i * edge 1 j (j+1) := by
    have ht : b j * bond i = bond i * b j := by
      rw [bond, mul_smul_comm, smul_mul_assoc, comm_two (b_anti h'.symm) (bc_anti j i)]
    rw [edge_bond, mul_assoc, bond_comm j i, ← mul_assoc, ht, mul_assoc]
  have g : b i * edge 1 j (j+1) = edge 1 j (j+1) * b i := h ▸ link_left hL j
  calc
    _ = (b i*bond i) * edge 1 j (j+1) := by rw [edge_bond i]
    _ = _ := by rw [mul_assoc, ← hh, ← mul_assoc, g, mul_assoc, ← edge_bond i]

/-- Bound the sum at equal weights. When a link is absent it contributes zero. -/
private theorem total_norm (hk : 2 ≤ k+1) (x : Fin (k+1)) :
    ‖b x + b (x+1) + (leftLink k x + rightLink k x)‖ ≤ 2 * Real.sqrt 2 := by
  have h₁ := norm_pair (b_herm x) (b_herm (x+1)) (b_sq x) (b_sq (x+1))
    (b_anti (succ_ne hk x).symm)
  have main (ht : ‖leftLink k x + rightLink k x‖ ≤ Real.sqrt 2) :
      ‖b x + b (x+1) + (leftLink k x + rightLink k x)‖ ≤ 2 * Real.sqrt 2 := by
    exact (norm_add_le _ _).trans ((add_le_add h₁ ht).trans (by linarith))
  have h₀ : (1:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hl (j : Fin (k+1)) : ‖localLink k x j‖ ≤ 1 := by
    unfold localLink
    split
    · simp
    · exact cube_norm _ _
  by_cases a : x-1 = Fin.last k ∨ x-1 = x
  · apply main
    rw [leftLink, localLink, if_pos a, zero_add, rightLink]
    split
    · simp
    · exact (hl _).trans h₀
  by_cases h : x+1 = x-1
  · apply main
    rw [rightLink, if_pos h, add_zero]
    exact (hl _).trans h₀
  by_cases d : x+1 = Fin.last k ∨ x+1 = x
  · apply main
    rw [rightLink, if_neg h, localLink, if_pos d, add_zero]
    exact (hl _).trans h₀
  have sub : x-1+1 = x := sub_add_cancel _ _
  have nx := succ_ne hk x
  have nl : x-1 ≠ x := fun e => a (.inr e)
  have eq : leftLink k x = edge 1 (x-1) (x-1+1) := if_neg a
  have eq' : rightLink k x = edge 1 (x+1) (x+1+1) := by rw [rightLink, if_neg h, localLink, if_neg d]
  have eh (i : Fin (k+1)) := edge_herm 1 (succ_ne hk i).symm
  by_cases h' : x+1+1 = x-1
  · rw [eq, eq']
    have ac := link_left hk (x-1)
    have ac' : b x * edge 1 (x-1) (x-1+1) = edge 1 (x-1) (x-1+1) * b x := by
      conv_lhs => lhs; rw [← sub]
      conv_rhs => rhs; rw [← sub]
      exact ac
    exact norm_four (b_herm _) (b_herm _) (eh _) (eh _) (b_sq _) (b_sq _)
      (link_sq hk _) (link_sq hk _) (b_anti nx.symm)
      (anti_edge 1 (b_anti nx.symm) (b_anti (by rw [h']; exact nl.symm)) (bc_anti _ _))
      (anti_edge 1 (b_anti h) (b_anti (by rw [sub]; exact nx)) (bc_anti _ _))
      ac' (link_right hk _) (link_pair hk h' (by rw [sub]; exact nx.symm))
  · apply main
    rw [eq, eq']
    apply norm_pair (eh _) (eh _) (link_sq hk _) (link_sq hk _)
    exact eq_neg_of_add_eq_zero_left (edge_far 1 (Ne.symm h) (Ne.symm h') (by rw [sub]; exact nx.symm)
      (fun e => Ne.symm h (add_right_cancel e)))

/-- Interpolate the linear pair and the sum at equal weights. -/
private theorem local_norm {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (hk : 2 ≤ k+1) (x : Fin (k+1)) :
    ‖bracket (severed α x) (edge 1 x (x+1))‖ ≤ 2 * Real.sqrt 2 := by
  let A := b x + b (x+1)
  let B := leftLink k x + rightLink k x
  let C := (1-α) • A + α • B
  have na : ‖A‖ ≤ Real.sqrt 2 := norm_pair (b_herm _) (b_herm _) (b_sq _) (b_sq _)
    (b_anti (succ_ne hk x).symm)
  have nb : ‖A+B‖ ≤ 2 * Real.sqrt 2 := total_norm hk x
  have nc : ‖C‖ ≤ Real.sqrt 2 := by
    have ha' : 0 ≤ 1-2*α := by linarith [ha.2]
    have t : C = (1-2*α) • A + α • (A+B) := by
      rw [smul_add α A B, ← add_assoc, ← add_smul, show 1-2*α+α = 1-α by ring]
    rw [t]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha', abs_of_nonneg ha.1]
    nlinarith [mul_le_mul_of_nonneg_left na ha', mul_le_mul_of_nonneg_left nb ha.1]
  rw [bracket_local α hk x]
  let V := edge 1 x (x+1)
  have nv : ‖V‖ ≤ 1 := cube_norm _ _
  change ‖C * V + V * C‖ ≤ _
  exact (norm_add_le _ _).trans (((add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans
    (by nlinarith [mul_le_mul nc nv (norm_nonneg _) (Real.sqrt_nonneg _)]))

private theorem block_sum (α : ℝ) (k : ℕ) :
    block k α = ∑ i : Fin (k+1), ((1-α) • b i + if i = Fin.last k then 0
        else α • edge 1 i (i+1)) := by
  have e (i : Fin (k+1)) : lineTerm α i +
      (if i = Fin.last k then (1-α) • b (Fin.last k) else 0) =
      (1-α) • b i + if i = Fin.last k then 0 else α • edge 1 i (i+1) := by
    by_cases h : i = Fin.last k
    · subst i; simp [lineTerm]
    · have hl : i.val+1 < k+1 := by have := mt Fin.ext h; simp at this; omega
      rw [lineTerm, dif_pos hl, ← as_succ i hl, if_neg h, if_neg h, add_zero, edge_split]
  simp_rw [← e]
  simp [block, lineQ, Finset.sum_add_distrib]

private theorem severed_last (α : ℝ) (k : ℕ) :
    severed α (Fin.last k) = block k α := by
  simp [severed, block_sum]

private theorem severed_interior (α : ℝ) {x : Fin (k+1)} (h : x ≠ Fin.last k) :
    block k α = severed α x + α • edge 1 x (x+1) := by
  have e (i : Fin (k+1)) :
      (1-α) • b i + (if i = Fin.last k then 0 else α • edge 1 i (i+1)) =
      ((1-α) • b i + if i = Fin.last k ∨ i = x then 0 else α • edge 1 i (i+1)) +
        (if i = x then α • edge 1 x (x+1) else 0) := by
    by_cases hi : i = x
    · subst i; simp [h]
    · simp [hi]
  rw [block_sum]
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp [severed]

private theorem ring_severed (α : ℝ) (k : ℕ) :
    charge (k+1) α =
      severed α (Fin.last k) + α • edge 1 (Fin.last k) (Fin.last k + 1) := by
  rw [severed_last, block, ring_line, edge_split, add_assoc]
  simp

private theorem block_minimum (n : ℕ) (α : ℝ) :
    ∃ e, Bottom (energy (block n α)) e :=
  has_bottom (energy_psd (block_herm _ _)).isHermitian

def cutE (α : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (block_minimum n α).choose

theorem cut_bottom (n : ℕ) (α : ℝ) : Bottom (energy (block n α)) (cutE α (n+1)) :=
  (block_minimum n α).choose_spec

private def joinSite (m n : ℕ) := Fin.castAdd (n+1) (Fin.last m)

private theorem severed_split (m n : ℕ) (α : ℝ) :
    splitAtCut (m+1) (n+1) (severed α (joinSite m n)) =
      block m α ⊗ₖ (1 : Register (n+1)) + parity (m+1) ⊗ₖ block n α := by
  let x := joinSite m n
  let y := Fin.natAdd (m+1) (0 : Fin (n+1))
  have hx : x ≠ Fin.last (m+1+n) := by
    intro e
    have h := congrArg Fin.val e
    simp [x, joinSite] at h
    omega
  have hy : x + 1 = y := by
    rw [as_succ x (by simp [x, joinSite])]
    apply Fin.ext
    simp [x, y, joinSite]
  have last : Fin.last (m+1+n) = Fin.natAdd (m+1) (Fin.last n) := by
    apply Fin.ext
    simp
  have hh : severed α x = separated m n α + (1-α) • b x +
      (1-α) • b (Fin.natAdd (m+1) (Fin.last n)) := by
    have t := severed_interior α hx
    erw [block, hy, last] at t
    rw [separated, show seam m n α = edge α x y by rfl, edge_split]
    rw [eq_sub_of_add_eq t.symm]
    change lineQ (m+1+(n+1)) α + _ - _ = _
    abel
  have zm : splitAtCut (m+1) (n+1) ((1-α) • b x) =
      ((1-α) • b (Fin.last m)) ⊗ₖ (1 : Register (n+1)) := by
    unfold x joinSite
    rw [← Complex.coe_smul, split_scale, ← Complex.coe_smul (1-α), b, b,
      split_majorana_left, smul_kronecker]
  have zn : splitAtCut (m+1) (n+1) ((1-α) • b (Fin.natAdd (m+1) (Fin.last n))) =
      parity (m+1) ⊗ₖ ((1-α) • b (Fin.last n)) := by
    rw [← Complex.coe_smul, split_scale, ← Complex.coe_smul (1-α), b, b,
      split_majorana_right, kronecker_smul]
  rw [hh, split_add, split_add, split_separated, zm, zn, block, block, add_kronecker,
    kronecker_add]
  abel

private theorem split_cut_energy (m n : ℕ) (α : ℝ) :
    splitAtCut (m+1) (n+1) (energy (severed α (joinSite m n))) =
      energy (block m α) ⊗ₖ (1 : Register (n+1)) +
        (1 : Register (m+1)) ⊗ₖ energy (block n α) := by
  have h' (X : Register (m+1)) (Y : Register (n+1)) :
      (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by ext; simp
  have he : parity (m+1) * block m α = -(block m α * parity (m+1)) := by
    rw [block, mul_add, add_mul, parity_line, mul_smul_comm, smul_mul_assoc,
      b, parity_odd _ _ sx_sz, smul_neg, neg_add]
  rw [energy, split_scale, split_mul, severed_split]
  simp only [mul_add, add_mul, ← mul_kronecker_mul, mul_one, one_mul, parity_sq,
    he, h', energy, smul_kronecker, kronecker_smul, smul_add, smul_neg]
  abel

private theorem severed_bottom (m n : ℕ) (α : ℝ) :
    Bottom (energy (severed α (joinSite m n))) (cutE α (m+1) + cutE α (n+1)) := by
  have h := (cut_bottom m α).tensor (cut_bottom n α)
  rw [← split_cut_energy m n α, splitAtCut] at h
  have h' := h.relabel (glue (m+1) (n+1)).symm
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h'

private theorem commute_link [NeZero L] (x : Fin L) :
    c x * edge 1 x (x+1) = edge 1 x (x+1) * c x := by
  rw [edge_bond, ← mul_assoc, cb_anti, neg_mul, mul_assoc, c_bond_anti, mul_neg, neg_neg,
    mul_assoc]

private theorem anti_severed (α : ℝ) (x : Fin (k+1)) :
    c x * severed α x = -(severed α x * c x) := by
  rw [severed, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, add_mul, neg_add, mul_smul_comm, smul_mul_assoc, cb_anti, smul_neg]
  congr 1
  split
  · simp
  next h =>
    rw [mul_smul_comm, smul_mul_assoc, anti_edge 1 (cb_anti _ _) (cb_anti _ _)
      (c_anti (show x ≠ i from fun e => h (.inr e.symm))), smul_neg]

private theorem shift_bottom {A : Register L} {a : ℝ} (h : Bottom A a) (r : ℝ) :
    Bottom (A + (r : ℂ) • 1) (a+r) := by
  constructor
  · rw [Complex.ofReal_add, add_smul, add_sub_add_right_eq_sub]
    exact h.1
  obtain ⟨v, hv, he⟩ := h.2
  exact ⟨v, hv, by rw [add_mulVec, smul_mulVec, one_mulVec, he, Complex.ofReal_add, add_smul]⟩

/-- The lower estimate uses the bracket norm. For the upper estimate, conjugate
the ground energy inequality by the string ending in Y at the cut and average. -/
private theorem link_bounds {α a b' : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ))
    (hk : 2 ≤ k+1) (x : Fin (k+1))
    (hs : Bottom (energy (severed α x)) a)
    (hr : Bottom (energy (severed α x + α • edge 1 x (x+1))) b') :
    a + α^2/2 - Real.sqrt 2 * α ≤ b' ∧ b' ≤ a + α^2/2 := by
  let Q := severed α x
  let V := edge 1 x (x+1)
  let A := energy Q + ((α^2/2 : ℝ) : ℂ) • 1
  let B := (1/2 : ℂ) • (α • bracket Q V)
  have hA : Bottom A (a + α^2/2) := shift_bottom hs _
  have e : energy (Q + α • V) = A + B := by
    have hh : (1/2 : ℂ) • ((α*α) • (V*V)) = ((α^2/2 : ℝ) : ℂ) • (1 : Register (k+1)) := by
      rw [show V*V = 1 from link_sq hk x, ← Complex.coe_smul, smul_smul]
      congr 1
      push_cast
      ring
    unfold A B
    rw [← hh]
    simp only [energy, bracket, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul]
    abel
  have hb : Bottom (A+B) b' := e ▸ hr
  constructor
  · have t : ‖A - (A+B)‖ ≤ Real.sqrt 2 * α := by
      rw [sub_add_cancel_left, norm_neg]
      unfold B
      rw [norm_smul, norm_smul, norm_div, norm_one, Complex.norm_ofNat, Real.norm_eq_abs,
        abs_of_nonneg ha.1]
      have hV : ‖bracket Q V‖ ≤ 2 * Real.sqrt 2 := local_norm ha hk x
      nlinarith [mul_le_mul_of_nonneg_left hV ha.1]
    linarith [hA.le_add hb t]
  · have ct : c x * Q = -(Q * c x) := anti_severed α x
    have cv : c x * V = V * c x := commute_link x
    have cs : c x * A * c x = A := by
      unfold A energy
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_one, c_sq]
      congr 2
      rw [← mul_assoc, ct, neg_mul, mul_assoc, ct, mul_neg, neg_neg, mul_assoc,
        mul_assoc, c_sq, mul_one]
    have cb : c x * B * c x = -B := by
      unfold B bracket
      rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← smul_neg, ← smul_neg]
      congr 2
      rw [mul_add, add_mul, ← mul_assoc (c x), ← mul_assoc (c x), ct, cv, neg_mul,
        mul_assoc Q, cv, mul_assoc V, ct, mul_neg, neg_mul, neg_mul]
      simp only [mul_assoc, c_sq, mul_one, neg_add]
    have d := hb.1.conjTranspose_mul_mul_same (c x)
    rw [c_herm, mul_sub, sub_mul, mul_add, add_mul, cs, cb, mul_smul_comm, smul_mul_assoc,
      mul_one, c_sq] at d
    have hh : (A - (b' : ℂ) • 1).PosSemidef := by
      have g := (hb.1.add d).smul (show (0 : ℝ) ≤ 1/2 by norm_num)
      rwa [show (A+B-(b' : ℂ) • 1) + (A + -B - (b' : ℂ) • 1) =
        (2 : ℝ) • (A - (b' : ℂ) • 1) by rw [two_smul]; abel, smul_smul,
          show (1/2 : ℝ)*2 = 1 by norm_num, one_smul] at g
    obtain ⟨v, hv, he⟩ := hA.2
    exact eigen_ge hh hv he

private theorem join_bounds {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (m n : ℕ) :
    cutE α m + cutE α n + α^2/2 - Real.sqrt 2 * α ≤ cutE α (m+n) ∧
      cutE α (m+n) ≤ cutE α m + cutE α n + α^2/2 := by
  have hα : α^2/2 ≤ Real.sqrt 2 * α := by
    have h : (1:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith [ha.1, ha.2, mul_le_mul_of_nonneg_right h ha.1]
  cases m with
  | zero => simp [cutE]; constructor <;> nlinarith
  | succ m =>
    cases n with
    | zero => simp [cutE]; constructor <;> nlinarith
    | succ n =>
      have h : joinSite m n ≠ Fin.last (m+1+n) := by
        intro e
        have hh := congrArg Fin.val e
        simp [joinSite] at hh
        omega
      have hb := cut_bottom (m+1+n) α
      erw [severed_interior α h] at hb
      exact link_bounds ha (by omega : 2 ≤ m+1+n+1) (joinSite m n) (severed_bottom m n α) hb

theorem ring_bounds {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (n : ℕ) :
    cutE α (n+3) + α^2/2 - Real.sqrt 2 * α ≤ ringE α n ∧
      ringE α n ≤ cutE α (n+3) + α^2/2 := by
  have t := ring_bottom α n
  rw [ring_severed α (n+2)] at t
  have q := cut_bottom (n+2) α
  rw [← severed_last] at q
  exact link_bounds ha (by omega : 2 ≤ n+2+1) (Fin.last (n+2)) q t

theorem ring_cut {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (n : ℕ) :
    |ringE α n - cutE α (n+3)| ≤ 1 := by
  have h : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨h₁, h₂⟩ := ring_bounds ha n
  rw [abs_le]
  constructor <;> nlinarith [ha.1, ha.2, mul_le_mul_of_nonneg_right h ha.1]

theorem cut_limit {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) :
    Tendsto (fun n : ℕ => cutE α n / n) atTop (𝓝 (densityE α)) := by
  have hc : Tendsto (fun n : ℕ => (11 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 3, hc.eventually (gt_mem_nhds hε)] with n hn ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hp : (0 : ℝ) < ((k+3 : ℕ) : ℝ) := by positivity
  apply lt_of_le_of_lt _ ht
  rw [Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have hh := ring_cut ha k
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ (ringE α k) _).trans
    ((add_le_add hh (KitaevLimit.ring_error ha k)).trans (by norm_num))

/-- The same interval contains the energy of the ring and the length times the
limiting density. -/
theorem cut_bounds {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) {n : ℕ} (hn : n ≠ 0) :
    cutE α n + α^2/2 - Real.sqrt 2 * α ≤ n * densityE α ∧
      n * densityE α ≤ cutE α n + α^2/2 := by
  have hs : Subadditive (fun n => cutE α n + α^2/2) := by
    intro m n
    linarith [(join_bounds ha m n).2]
  let c := Real.sqrt 2 * α-α^2/2
  have ht : Subadditive (fun n => c - cutE α n) := by
    unfold c
    intro m n
    linarith [(join_bounds ha m n).1]
  have hc (x : ℝ) : Tendsto (fun n : ℕ => x / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo := sub_limit_bound hs (e := densityE α)
    (by simpa only [add_div, add_zero] using (cut_limit ha).add (hc _)) hn
  have hhi := sub_limit_bound ht (e := -densityE α)
    (by simpa only [sub_div, zero_sub] using (hc c).sub (cut_limit ha)) hn
  have hp : (0 : ℝ) < n := by positivity
  rw [le_div_iff₀ hp] at hlo hhi
  unfold c at hhi
  constructor <;> linarith

theorem ring_error {α : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (n : ℕ) :
    |ringE α n - ((n+3 : ℕ) : ℝ) * densityE α| ≤ Real.sqrt 2 * α := by
  have r := ring_bounds ha n
  have s := cut_bounds ha (n := n+3) (by omega)
  rw [abs_le]
  constructor <;> linarith [r.1, r.2, s.1, s.2]

/-- The error for the periodic spin Hamiltonian vanishes at zero coupling. -/
theorem spin_error {α E : ℝ} (ha : α ∈ Icc 0 (1/2 : ℝ)) (n : ℕ)
    (g : spinGround (n+1) α E) :
    |E / ((n+3 : ℕ) : ℝ) - densityE α| ≤ Real.sqrt 2 * α / ((n+3 : ℕ) : ℝ) := by
  have he : E = ringE α n := ground_unique ((spinGround_iff _ _ _).mp g) (ring_ground α n)
  have hp : (0 : ℝ) < ((n+3 : ℕ) : ℝ) := by positivity
  rw [he, div_sub' hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (ring_error ha n) hp.le

end
end Theory.KitaevPauli
