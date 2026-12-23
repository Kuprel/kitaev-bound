import Kitaev.Upper.Interaction

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ} {a b : ℤ}

variable {x y z : Register N} {D : ℝ}

/-! ### Only the three interaction terms at a cut contribute to transport -/

theorem extend_right_one (lo : a+2 ≤ b) :
    restricted N s a (b+1)-restricted N s a b =
      onsite N s b + bond N s (b-1) + triple N (b-2) := by
  rw [restricted,restricted,piece_split _ (b:=b) (by omega) (by omega),
    piece_split (bond N s) (b:=b-1) (by omega) (by omega),
    piece_split (triple N) (b:=b-2) (by omega) (by omega),
    piece_one _ (show b+1=b+1 from rfl),piece_one (bond N s) (show b+1-1=b-1+1 by omega),
    piece_one (triple N) (show b+1-2=b-2+1 by omega)]
  abel

theorem extend_left_one (lo : a+2 ≤ b) :
    restricted N s (a-1) b-restricted N s a b =
      onsite N s (a-1)+bond N s (a-1)+triple N (a-1) := by
  have sp (f : ℤ → Register N) {e : ℤ} (h : a ≤ e) :
      piece f (a-1) e = f (a-1)+piece f a e := by
    rw [piece_split _ (b:=a) (by omega) h,piece_one _ (show a=a-1+1 by omega)]
  rw [restricted,restricted,sp _ (by omega),sp _ (by omega),sp _ (by omega)]
  abel

theorem br_close (hx : Commute x z) :
    ‖br x y‖ ≤ 2*‖x‖*‖z-y‖ := by
  have h := br_norm x (z-y)
  rwa [br_sub,br_eq hx,zero_sub,norm_neg] at h

/-- The second three-site term enters only for a two-site extension. -/
def nearFlux (k : ℕ) : ℝ := if k = 1 then 13/25 else 51/50

/-- Units of time in which the interaction terms stay below the constants of the light cone. -/
structure Slow (N : ℕ) [NeZero N] (s g : ℝ) : Prop where
  nonneg : 0 ≤ g
  le_one : g ≤ 1
  bond : ∀ i, g*‖bond N s i‖ ≤ 13/50

theorem Slow.unit (hs : s ∈ Icc 0 (1/96)) : Slow N s 1 :=
  ⟨zero_le_one, le_rfl, fun i => by rw [one_mul]; exact bond_small hs i⟩

variable {g : ℝ}

theorem Slow.triple (h : Slow N s g) (i : ℤ) : g*‖JW.triple N i‖ ≤ 1/4 :=
  (mul_le_of_le_one_left (norm_nonneg _) h.le_one).trans (triple_small i)

theorem flux (k : ℕ) {u v w B C E : Register N} (hg : 0 ≤ g)
    (a : Commute B v) (b : Commute C w) (c : Commute E v)
    (p : g*‖B‖ ≤ 13/50) (q : g*‖C‖ ≤ 1/4) (r : g*‖E‖ ≤ 1/4)
    (e : ‖y‖ ≤ ‖br B u‖ + ‖br C u‖ + (if k = 1 then 0 else ‖br E u‖)) :
    g*‖y‖ ≤ nearFlux k*‖v-u‖ + 1/2*‖w-u‖ := by
  apply (mul_le_mul_of_nonneg_left e hg).trans
  unfold nearFlux
  split <;> linarith [mul_le_mul_of_nonneg_left (br_close (y:=u) a) hg,
    mul_le_mul_of_nonneg_left (br_close (y:=u) b) hg,
    mul_le_mul_of_nonneg_left (br_close (y:=u) c) hg,
    mul_le_mul_of_nonneg_right p (norm_nonneg (v-u)),mul_le_mul_of_nonneg_right q (norm_nonneg (w-u)),
    mul_le_mul_of_nonneg_right r (norm_nonneg (v-u))]

theorem right_flux (hg : Slow N s g) (lo : a+2 ≤ b) (hi : b+2 ≤ a+N)
    (u : Within a b x) (v : Within a (b-1) y) (w : Within a (b-2) z)
    {k : ℕ} (hk : k=1 ∨ k=2) :
    g*‖br (restricted N s a (b+k)-restricted N s a b) x‖ ≤
      nearFlux k*‖y-x‖ + 1/2*‖z-x‖ := by
  apply flux k hg.nonneg ((bond_here (s:=s) (b-1)).right (bond_even _) v le_rfl (by omega))
    ((triple_here (b-2)).right (triple_even _) w le_rfl (by omega))
    ((triple_here (b-1)).right (triple_even _) v le_rfl (by omega))
    (hg.bond _) (hg.triple _) (hg.triple _)
  have a0 := (site_here (s:=s) b).right (site_even _) u le_rfl (by omega)
  have a1 := (site_here (s:=s) (b+1)).right (site_even _) u (by omega) (by omega)
  have a2 := (bond_here (s:=s) b).right (bond_even _) u le_rfl (by omega)
  have h : ‖br (restricted N s a (b+1)-restricted N s a b) x‖ ≤
      ‖br (bond N s (b-1)) x‖ + ‖br (triple N (b-2)) x‖ := by
    rw [extend_right_one lo,br_add',br_add',br_eq a0,zero_add]
    exact norm_add_le ..
  rcases hk with rfl|rfl
  · push_cast
    simpa only [if_true,add_zero] using h
  push_cast
  rw [show b+2=b+1+1 by omega,
    show restricted N s a (b+1+1)-restricted N s a b =
      (restricted N s a (b+1)-restricted N s a b) +
      (restricted N s a (b+1+1)-restricted N s a (b+1)) by abel,
    extend_right_one (by omega : a+2 ≤ b+1),br_add',br_add' (_+_),br_add',br_eq a1,
    show b+1-1=b by omega,br_eq a2,zero_add,zero_add,show b+1-2=b-1 by omega]
  exact (norm_add_le ..).trans (add_le_add h le_rfl)

theorem left_flux (hg : Slow N s g) (lo : a+2 ≤ b) (hi : b ≤ a-2+N)
    (u : Within a b x) (v : Within (a+1) b y) (w : Within (a+2) b z)
    {k : ℕ} (hk : k=1 ∨ k=2) :
    g*‖br (restricted N s (a-k) b-restricted N s a b) x‖ ≤
      nearFlux k*‖y-x‖ + 1/2*‖z-x‖ := by
  apply flux k hg.nonneg ((bond_here (s:=s) (a-1)).left (bond_even _) v (by omega) (by omega))
    ((triple_here (a-1)).left (triple_even _) w (by omega) (by omega))
    ((triple_here (a-2)).left (triple_even _) v (by omega) (by omega))
    (hg.bond _) (hg.triple _) (hg.triple _)
  have a0 := (site_here (s:=s) (a-1)).left (site_even _) u (by omega) (by omega)
  have a1 := (site_here (s:=s) (a-2)).left (site_even _) u (by omega) (by omega)
  have a2 := (bond_here (s:=s) (a-2)).left (bond_even _) u (by omega) (by omega)
  have h : ‖br (restricted N s (a-1) b-restricted N s a b) x‖ ≤
      ‖br (bond N s (a-1)) x‖ + ‖br (triple N (a-1)) x‖ := by
    rw [extend_left_one lo,br_add',br_add',br_eq a0,zero_add]
    exact norm_add_le ..
  rcases hk with rfl|rfl
  · push_cast
    simpa only [if_true,add_zero] using h
  push_cast
  rw [show a-2=a-1-1 by omega,
    show restricted N s (a-1-1) b-restricted N s a b =
      (restricted N s (a-1) b-restricted N s a b) +
      (restricted N s (a-1-1) b-restricted N s (a-1) b) by abel,
    extend_left_one (by omega : a-1+2 ≤ b),br_add',br_add' (_+_),br_add',
    show a-1-1=a-2 by omega,br_eq a1,br_eq a2,zero_add,zero_add]
  exact (norm_add_le ..).trans (add_le_add h le_rfl)

theorem periodic_piece {F : ℤ → Register N} (hf : ∀ i j, (shift N).t i (F j) = F (i+j))
    (a b : ℤ) : piece F (a+N) (b+N) = piece F a b := by
  rw [piece,piece,show b+N-(a+N)=b-a by omega]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (a+N+(j:ℤ))=(N:ℤ)+(a+j) by omega,← hf,Shift.tn]

theorem exterior_piece {F : ℤ → Register N} {r : ℤ}
    (hf : ∀ i j, (shift N).t i (F j) = F (i+j))
    (hf' : ∀ i, Within i (i+r) (F i)) (ef : ∀ i, EvenOp (F i))
    (hr : 1 ≤ r) (hu : r ≤ 3) (lo : a+2 ≤ b) (hi : b+4 ≤ a+N) (u : Within a b x) :
    br (piece F a (a+N)) x =
      br (piece F a (b+2-(r-1))) x + br (piece F (a-2) (b-(r-1))) x -
      br (piece F a (b-(r-1))) x := by
  let l := b+2-(r-1)
  have m : Within b (a+N) (piece F l (a-2+N)) := piece_within hf' (by dsimp [l];omega) (by omega)
  have c := m.right (piece_even ef _ _) u le_rfl le_rfl
  rw [piece_split F (b:=l) (by dsimp [l];omega) (by dsimp [l];omega),
    piece_split F (a:=l) (b:=a-2+N) (by dsimp [l];omega) (by omega),
    periodic_piece hf, piece_split F (a:=a-2) (b:=a) (c:=b-(r-1)) (by omega) (by omega),
    br_add',br_add',br_eq c,zero_add,br_add' (piece F (a-2) a)]
  dsimp [l]
  abel

theorem boundary_pair (lo : a+2 ≤ b) (hi : b+4 ≤ a+N) (u : Within a b x) :
    br (H N s - restricted N s a b) x =
      br (restricted N s a (b+2) - restricted N s a b) x +
      br (restricted N s (a-2) b - restricted N s a b) x := by
  have t := exterior_piece (site_t (s:=s)) site_here site_even (by omega) (by omega) lo hi u
  have q := exterior_piece (bond_t (s:=s)) bond_here bond_even (by omega) (by omega) lo hi u
  have v := exterior_piece triple_t triple_here triple_even (by omega) (by omega) lo hi u
  norm_num only [sub_self,sub_zero,show (2:ℤ)-1=1 by norm_num,show (3:ℤ)-1=2 by norm_num] at t q v
  rw [full_split a]
  simp only [restricted,br_sub',br_add',t,q,v]
  abel

end JW

end
end Theory.KitaevStrict
