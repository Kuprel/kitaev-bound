import Kitaev.Upper.Interface

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Restricting an operator to a local vacuum sector -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

/-- Multiplication by a product of occupation tests has the same norm
as multiplication by the global vacuum, if unused cells can be flipped. -/
structure Frame (C : Cells T) (u : ℤ → A) : Prop where
  sa : ∀ i, star (u i) = u i
  sq : ∀ i, u i * u i = 1
  flip : ∀ i, u i * C.e i * u i = 1 - C.e i
  other : ∀ i j, ¬ Int.ModEq N i j → Commute (u i) (C.e j)
  single : ∀ x : A, ∃ c : ℂ, C.vac*x*C.vac = c • C.vac

structure System (T : Shift N A) extends Pair T where
  u : ℤ → A
  us : ∀ (i j : ℤ), T.t i (u j) = u (i+j)
  fz : Frame p u
  fx : Frame q u

variable [PartialOrder A] [StarOrderedRing A]

theorem flip_norm {x p u : A} (hp : IsStarProjection p)
    (su : star u = u) (f : u*p*u=1-p)
    (h : Commute p x) (g : Commute u x) : ‖x‖ ≤ ‖x*p‖ := by
  let z := star x * x
  let d := ‖x*p‖ * ‖x*p‖
  have c : Commute p z := (Commute.star_right (by rw [ps hp]; exact h)).mul_right h
  have a : Commute u z := (Commute.star_right (by rw [su]; exact g)).mul_right g
  have k : z*p = star (x*p)*(x*p) := by
    rw [star_mul, ps hp, ← mul_assoc, mul_assoc p (star x) x]
    change z*p = p*z*p
    rw [c.eq, mul_assoc z p p, pm hp]
  have m : z*p ≤ d • p := by
    apply leP _ hp (by rw [mul_assoc, pm hp]) (by rw [k, CStarRing.norm_star_mul_self])
    rw [k]
    exact IsSelfAdjoint.of_nonneg (star_mul_self_nonneg _)
  have n := star_right_conjugate_le_conjugate m u
  rw [su, ← mul_assoc, a.eq, mul_assoc z, mul_assoc z, f, mul_smul_comm, smul_mul_assoc, f] at n
  have l : z ≤ d • (1:A) := by
    simpa only [← mul_add, ← smul_add, add_sub_cancel, mul_one] using add_le_add m n
  have v := (CStarAlgebra.norm_le_iff_le_algebraMap z (show 0 ≤ d by dsimp [d]; positivity)
    (star_mul_self_nonneg _)).mpr (by rw [Algebra.algebraMap_eq_smul_one]; exact l)
  change ‖star x * x‖ ≤ ‖x*p‖ * ‖x*p‖ at v
  rw [CStarRing.norm_star_mul_self] at v
  nlinarith [norm_nonneg (x*p)]

namespace Frame
variable {C : Cells T} {u : ℤ → A}

theorem restrict_norm (F : Frame C u) {a : ℤ} {m : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a m i → Commute (C.e i) x ∧ Commute (u i) x)
    (h : m ≤ N) : ‖x * C.V a m‖ ≤ ‖x*C.V a N‖ := by
  have step (n : ℕ) (hn : m ≤ n) (hn' : n < N) :
      ‖x * C.V a n‖ ≤ ‖x*C.V a (n+1)‖ := by
    obtain ⟨l,k⟩ := loc (a+n) (out_after (by omega) (by omega))
    have b : Commute (u (a+n)) (C.V a n) :=
      (C.Vcom fun j hj hk => (F.other _ _ (fun w => mod_ne hk (by omega) w.symm)).symm).symm
    rw [Cells.VS, ← mul_assoc]
    exact flip_norm (C.proj _) (F.sa _) (F.flip _)
      (l.mul_right (C.comV ..).symm) (k.mul_right b)
  have grow (n : ℕ) (hn : m ≤ n) (hh : n ≤ N) :
      ‖x * C.V a m‖ ≤ ‖x*C.V a n‖ := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (ih (by omega)).trans (step n hn hh)
  exact grow N h le_rfl

theorem to_vac [NeZero N] (F : Frame C u) {a : ℤ} {m : ℕ} {x : A}
    (loc : ∀ i, ¬ inside N a m i → Commute (C.e i) x ∧ Commute (u i) x) :
    ‖x*C.V a m‖ ≤ ‖x*C.vac‖ := by
  rcases le_total m N with h|h
  · exact (F.restrict_norm loc h).trans_eq (by rw [C.v_full _ le_rfl])
  · rw [C.v_full _ h]

end Frame

namespace System

variable (S : System T)

/-- Support tested by both families of cells and their common flips. -/
def Near (a : ℤ) (n : ℕ) (x : A) : Prop :=
  ∀ i, ¬ inside N a n i →
    Commute (S.p.e i) x ∧ Commute (S.q.e i) x ∧ Commute (S.u i) x

namespace Near
variable {S : System T} {a b : ℤ} {m n : ℕ} {x y : A}

theorem mono (hx : S.Near a m x) (lo : b ≤ a) (hi : a+m ≤ b+n) : S.Near b n x :=
  fun i h => hx i (fun e => h (inside_mono lo hi e))

theorem add (hx : S.Near a m x) (hy : S.Near a m y) : S.Near a m (x+y) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx i h
  obtain ⟨u',v',w'⟩ := hy i h
  exact ⟨u.add_right u', v.add_right v', w.add_right w'⟩

theorem sub (hx : S.Near a m x) (hy : S.Near a m y) : S.Near a m (x-y) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx i h
  obtain ⟨u',v',w'⟩ := hy i h
  exact ⟨u.sub_right u', v.sub_right v', w.sub_right w'⟩

theorem mul (hx : S.Near a m x) (hy : S.Near a m y) : S.Near a m (x*y) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx i h
  obtain ⟨u',v',w'⟩ := hy i h
  exact ⟨u.mul_right u', v.mul_right v', w.mul_right w'⟩

theorem real (hx : S.Near a m x) (b : ℝ) : S.Near a m (b • x) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx i h
  exact ⟨u.smul_right b,v.smul_right b,w.smul_right b⟩

theorem one : S.Near a m 1 :=
  fun _ _ => ⟨Commute.one_right _,Commute.one_right _,Commute.one_right _⟩

theorem adj (hx : S.Near a m x) : S.Near a m (star x) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx i h
  exact ⟨Commute.star_right (by rw [ps (S.p.proj _)]; exact u),
    Commute.star_right (by rw [ps (S.q.proj _)]; exact v),
    Commute.star_right (by rw [S.fz.sa]; exact w)⟩

theorem shift (hx : S.Near a m x) (d : ℤ) : S.Near (d+a) m (T.t d x) := by
  intro i h
  obtain ⟨u,v,w⟩ := hx (i-d) (mt (inside_shift d).mpr h)
  have a' := u.map (T.t d)
  have b' := v.map (T.t d)
  have c' := w.map (T.t d)
  simpa only [Cells.shift, S.us, add_sub_cancel] using And.intro a' (And.intro b' c')

theorem sum {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ k ∈ s, S.Near a m (f k)) :
    S.Near a m (∑ k ∈ s, f k) :=
  fun i hi => ⟨Commute.sum_right _ _ _ (fun k hk => (h k hk i hi).1),
    Commute.sum_right _ _ _ (fun k hk => (h k hk i hi).2.1),
    Commute.sum_right _ _ _ (fun k hk => (h k hk i hi).2.2)⟩

theorem z (hx : S.Near a m x) (i : ℤ) (h : ¬ inside N a m i) :
    Commute (S.p.e i) x ∧ Commute (S.u i) x := ⟨(hx i h).1,(hx i h).2.2⟩

theorem X (hx : S.Near a m x) (i : ℤ) (h : ¬ inside N a m i) :
    Commute (S.q.e i) x ∧ Commute (S.u i) x := (hx i h).2

end Near

theorem near_p {a i : ℤ} {m : ℕ} (lo : a+1 ≤ i) (hi : i+1 < a+m) :
    S.Near a m (S.p.e i) := by
  intro j h
  have x : ¬Int.ModEq N j i := fun g => h ⟨i,by omega,by omega,g⟩
  have y : ¬Int.ModEq N i (j+1) := by
    intro g
    exact h ⟨i-1,by omega,by omega,by simpa using g.symm.sub_right 1⟩
  exact ⟨S.p.com j i,(S.far _ _ (fun g => x g.symm) y).symm,S.fz.other _ _ x⟩

theorem near_q {a i : ℤ} {m : ℕ} (lo : a+1 ≤ i) (hi : i+1 < a+m) :
    S.Near a m (S.q.e i) := by
  intro j h
  have x : ¬Int.ModEq N j i := fun g => h ⟨i,by omega,by omega,g⟩
  have y : ¬Int.ModEq N j (i+1) := fun g => h ⟨i+1,by omega,hi,g⟩
  exact ⟨S.far _ _ x y,S.q.com j i,S.fx.other _ _ x⟩

/-- A bound uniform in the choice of the two product sectors. -/
def IsOne (C : Cells T) := C = S.p ∨ C = S.q

theorem near_cell {C : Cells T} (k : S.IsOne C) {a i : ℤ} {m : ℕ}
    (lo : a+1 ≤ i) (hi : i+1 < a+m) : S.Near a m (C.e i) := by
  rcases k with rfl|rfl
  · exact S.near_p lo hi
  · exact S.near_q lo hi

theorem near_cells {C : Cells T} (k : S.IsOne C) {a i : ℤ} {m n : ℕ}
    (lo : a+1 ≤ i) (hi : i+n+1 ≤ a+m) : S.Near a m (C.V i n) := by
  induction n with
  | zero => exact .one
  | succ n ih =>
    rw [Cells.VS]
    exact (ih (by omega)).mul (S.near_cell k (by omega) (by omega))

theorem near_D {a i : ℤ} {m n : ℕ}
    (lo : a+1 ≤ i) (hi : i+n+2 ≤ a+m) : S.Near a m (S.D i n) := by
  have z := S.near_cells (C := S.p) (Or.inl rfl) (n := n+1) (m := m) lo (by omega)
  have q := S.near_cells (C := S.q) (Or.inr rfl) (n := n) (m := m) lo (by omega)
  have v : S.Near a m (1-S.q.V i n) := Near.one.sub q
  exact Near.one.sub (q.add (((v.mul z).mul v).real _))

theorem near_defect {w : ℕ} :
    S.Near (-1) (w+131) (S.defect w) := by
  have E : S.Near (-1) (w+131) (S.endpoint w) :=
    (S.near_cells (C:=S.p) (Or.inl rfl) (by omega) (by omega)).sub
    (S.near_cells (C:=S.p) (Or.inl rfl) (by omega) (by omega))
  have D : S.Near (-1) (w+131) (S.D 0 (w+128)) := S.near_D (by omega) (by omega)
  exact (D.real _).sub (E.sub ((D.mul E).mul D))

end System

end
end Theory.KitaevStrict
