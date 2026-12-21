import Kitaev.Stages.Launch

/-!
# Moving the left end

Here the extra bond comes before the onsite term. It commutes with
the next bond and with the triple two cuts to the left.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Half
variable {N : ℕ} [NeZero N] {s D : ℝ} {a b : ℤ} {x y z : Register N} {m w : ℕ}

def leftMid (N : ℕ) [NeZero N] (s : ℝ) (a b : ℤ) :=
  restricted N s a b + bond N s (a-1)

theorem left_eq (h : a+2 ≤ b) :
    restricted N s (a-1) b - leftMid N s a b = onsite N s (a-1) + triple N (a-1) := by
  rw [leftMid,← sub_sub,extend_left_one h]
  abel

theorem left_sa (hN : 2 < N) : IsSelfAdjoint (leftMid N s a b) :=
  (restricted_sa hN).add (sa_bond _)

theorem left_bond (hN : 2 < N) (hx : Off 0 (w+1) x) (ha : a ≤ -((w:ℤ)-1)-2)
    (hb : ((w:ℤ)-1)+3 ≤ b) (he : b ≤ a-2+N) (t : ℝ) :
    Commute (bond N s (a-2)) (evolve (leftMid N s a b) t x) := by
  apply evolve_comm (left_sa hN)
  · exact ((bond_here _).left (bond_even _) restricted_here (by omega) he).add_right (bb _ _)
  exact (bond_here _).left (bond_even _) ((inside_one hx).mono ha hb) (by omega) he

theorem left_triple (hN : 2 < N) (hx : Off 0 (w+1) x) (ha : a ≤ -((w:ℤ)-1)-2)
    (hb : ((w:ℤ)-1)+3 ≤ b) (he : b ≤ a-3+N) (t : ℝ) :
    Commute (triple N (a-3)) (evolve (leftMid N s a b) t x) := by
  apply evolve_comm (left_sa hN)
  · exact ((triple_here _).left (triple_even _) restricted_here (by omega) he).add_right
      (tb (by omega) (by omega))
  exact (triple_here _).left (triple_even _) ((inside_one hx).mono ha hb) (by omega) he

theorem left_step (hN : 2 < N) (hs : s ∈ Icc 0 (1/620)) (hx : Off 0 (w+1) x)
    (ha : a ≤ -((w:ℤ)-1)-4) (hb : ((w:ℤ)-1)+3 ≤ b) (he : b ≤ a-1+N) (t : ℝ) :
    fluxAt x (leftMid N s a b) (restricted N s (a-1) b) t ≤
      311/620*distAt x (restricted N s a b) (leftMid N s a b) t +
      1/2*distAt x (leftMid N s (a+2) b) (leftMid N s a b) t := by
  rw [fluxAt,left_eq (by omega),br_add']
  apply (norm_add_le ..).trans
  apply add_le_add (site_close hs ((site_here _).left (site_even _)
    (restricted_here.flow ((inside_one hx).mono (by omega) hb) (restricted_sa hN) _) (by omega) he))
  have z := left_triple (s:=s) (a:=a+2) hN hx (by omega) hb (by omega) t
  rw [show a+2-3=a-1 by omega] at z
  exact triple_close z

theorem left_extra (hN : 2 < N) (hx : Off 0 (w+1) x)
    (ha : a ≤ -((w:ℤ)-1)-2) (hb : ((w:ℤ)-1)+3 ≤ b) (he : b ≤ a-3+N) (t : ℝ) :
    br (leftMid N s (a-2) b-restricted N s (a-1) b) (evolve (leftMid N s a b) t x) =
      br (triple N (a-2)) (evolve (leftMid N s a b) t x) := by
  have y : Within (a-1) b (evolve (leftMid N s a b) t x) :=
    ((restricted_here.mono (by omega) le_rfl).add ((bond_here _).mono le_rfl (by omega))).flow
      ((inside_one hx).mono (by omega) hb) (left_sa hN) _
  have h : leftMid N s (a-2) b-restricted N s (a-1) b =
      onsite N s (a-2)+bond N s (a-2)+triple N (a-2)+bond N s (a-3) := by
    rw [leftMid,add_sub_right_comm,show a-2=a-1-1 by omega,extend_left_one (by omega),
      show a-1-1=a-2 by omega,show a-2-1=a-3 by omega]
  rw [h,br_add',br_add',br_add',
    br_eq ((site_here _).left (site_even _) y (by omega) (by omega)),
    br_eq (left_bond hN hx (by omega) hb (by omega) t),
    br_eq ((bond_here _).left (bond_even _) y (by omega) (by omega)),zero_add,zero_add,add_zero]

set_option maxHeartbeats 500000 in
theorem left_edge (hN : 2 < N) (hs : s ∈ Icc 0 (1/620)) (hx : Off 0 (w+1) x)
    (ha : a ≤ -((w:ℤ)-1)-4) (hb : ((w:ℤ)-1)+3 ≤ b) (he : b ≤ a-2+N) (t : ℝ) :
    fluxAt x (restricted N s a b) (restricted N s (a-2) b) t ≤
      (311/620+1/2)*distAt x (leftMid N s (a+1) b) (restricted N s a b) t +
      1/2*distAt x (leftMid N s (a+2) b) (restricted N s a b) t := by
  have y : Within a b (evolve (restricted N s a b) t x) :=
    restricted_here.flow ((inside_one hx).mono (by omega) hb) (restricted_sa hN) _
  have w := left_bond (s:=s) (a:=a+1) hN hx (by omega) hb (by omega) t
  have z := left_triple (s:=s) (a:=a+1) hN hx (by omega) hb (by omega) t
  have z' := left_triple (s:=s) (a:=a+2) hN hx (by omega) hb (by omega) t
  rw [show a+1-2=a-1 by omega] at w
  rw [show a+1-3=a-2 by omega] at z
  rw [show a+2-3=a-1 by omega] at z'
  have h : restricted N s (a-2) b - restricted N s a b =
      onsite N s (a-1)+bond N s (a-1)+triple N (a-1) +
      (onsite N s (a-2)+bond N s (a-2)+triple N (a-2)) := by
    rw [show a-2=a-1-1 by omega,← extend_left_one (by omega : a+2 ≤ b),
      ← extend_left_one (by omega : a-1+2 ≤ b)]
    abel
  rw [fluxAt,h,br_add',br_add',br_add',br_add',br_add',
    br_eq ((site_here _).left (site_even _) y (by omega) (by omega)),
    br_eq ((site_here _).left (site_even _) y (by omega) (by omega)),
    br_eq ((bond_here (a-2)).left (bond_even _) y (by omega) (by omega)),zero_add,zero_add,zero_add]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add (bond_close hs w) (triple_close z')))
    (triple_close z)).trans_eq
  unfold distAt
  ring

set_option maxHeartbeats 680000 in
theorem left_travel (hn : 4 < N) (hs : s ∈ Icc 0 (1/620)) (hx : Off 0 (w+1) x)
    (nx : ‖x‖ ≤ D) (lo : ((w:ℤ)-1)+3 ≤ b) (hi : b ≤ a-2+N) (ha : a = -((w:ℤ)-1)-4-(m:ℤ)) (t : ℝ) :
    ‖br (restricted N s (a-2) b-restricted N s a b) (evolve (restricted N s a b) t x)‖ ≤
      573/250 * (112/1000*(D/(9/5)^m)*Real.exp (573/250*|t|)) := by
  have hN : 2 < N := by omega
  let U (d : ℕ) := leftMid N s (-((w:ℤ)-1)-2-d) b
  let V (d : ℕ) := restricted N s (-((w:ℤ)-1)-2-d-1) b
  have p : Track x U V (m+1) := by
    refine ⟨fun _ => left_sa hN,fun _ => restricted_sa hN,?_,?_,?_,?_,?_⟩
    · intro d hd u y
      dsimp only [U,V]
      rw [show (-((w:ℤ)-1)-2)-↑(d+1:ℕ) = -((w:ℤ)-1)-2-d-1 by omega,leftMid,add_sub_cancel_left,
        show (-((w:ℤ)-1)-2)-d-1-1 = -((w:ℤ)-1)-2-d-2 by omega]
      exact bond_close hs (left_bond hN hx (by omega) lo (by omega) u)
    · intro d hd u
      dsimp only [U,V]
      rw [show (-((w:ℤ)-1)-2)-↑(d+1:ℕ)-1 = -((w:ℤ)-1)-2-↑(d+2:ℕ) by omega,
        show (-((w:ℤ)-1)-2)-d = -((w:ℤ)-1)-2-↑(d+2:ℕ)+2 by omega]
      exact left_step hN hs hx (by omega) lo (by omega) u
    · intro d hd u
      dsimp only [U,V]
      rw [show (-((w:ℤ)-1)-2)-↑(d+1:ℕ)-1 = -((w:ℤ)-1)-2-↑(d+2:ℕ) by omega,
        show (-((w:ℤ)-1)-2)-↑(d+1:ℕ) = -((w:ℤ)-1)-2-↑(d+2:ℕ)+1 by omega,
        show (-((w:ℤ)-1)-2)-d = -((w:ℤ)-1)-2-↑(d+2:ℕ)+2 by omega,
        show (-((w:ℤ)-1)-2)-↑(d+2+2:ℕ) = -((w:ℤ)-1)-2-↑(d+2:ℕ)-2 by omega]
      refine double_flux hn (K:=restricted N s (-((w:ℤ)-1)-2-↑(d+2:ℕ)-1) b)
        (i:=-((w:ℤ)-1)-2-↑(d+2:ℕ)-1) (j:=-((w:ℤ)-1)-2-↑(d+2:ℕ)-2)
        (B:=onsite N s (-((w:ℤ)-1)-2-↑(d+2:ℕ)-1)) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
      · exact left_eq (by omega)
      · exact left_extra hN hx (by omega) lo (by omega) u
      · exact site_close hs ((site_here _).left (site_even _)
          (restricted_here.flow ((inside_one hx).mono (by omega) lo) (restricted_sa hN) _)
          (by omega) (by omega))
      · have z := left_triple (s:=s) (a:=-((w:ℤ)-1)-2-↑(d+2:ℕ)+2) hN hx (by omega) lo (by omega) u
        rw [show (-((w:ℤ)-1)-2)-↑(d+2:ℕ)+2-3 = -((w:ℤ)-1)-2-↑(d+2:ℕ)-1 by omega] at z
        exact z
      · have mid : Within (-((w:ℤ)-1)-2-↑(d+2:ℕ)+1) b (leftMid N s (-((w:ℤ)-1)-2-↑(d+2:ℕ)+2) b) :=
          (restricted_here.mono (by omega) le_rfl).add ((bond_here _).mono (by omega) (by omega))
        exact (triple_here _).left (triple_even _)
          (mid.flow ((inside_one hx).mono (by omega) lo) (left_sa hN) _) (by omega) (by omega)
      · have z := left_triple (s:=s) (a:=-((w:ℤ)-1)-2-↑(d+2:ℕ)+1) hN hx (by omega) lo (by omega) u
        rw [show (-((w:ℤ)-1)-2)-↑(d+2:ℕ)+1-3 = -((w:ℤ)-1)-2-↑(d+2:ℕ)-2 by omega] at z
        exact z
    · intro hd u
      dsimp only [U,V]
      rw [show -((w:ℤ)-1)-2-↑(3:ℕ) = -((w:ℤ)-1)-2-↑(1:ℕ)-2 by omega]
      refine launch_next (i:=-((w:ℤ)-1)-2-↑(1:ℕ)-1) (j:=-((w:ℤ)-1)-2-↑(1:ℕ)-2)
        (B:=onsite N s (-((w:ℤ)-1)-2-↑(1:ℕ)-1)) ?_ ?_ ?_ ?_ ?_
      · exact left_sa hN
      · exact left_eq (by omega)
      · exact left_extra hN hx (by omega) lo (by omega) u
      · exact site_close hs ((site_here _).left (site_even _)
          (restricted_here.flow ((inside_one hx).mono (by omega) lo) (restricted_sa hN) _)
          (by omega) (by omega))
      · rw [show -((w:ℤ)-1)-2-↑(1:ℕ)-2 = -((w:ℤ)-1)-2-↑(0:ℕ)-3 by omega]
        exact left_triple hN hx (by omega) lo (by omega) _
    · intro d hd u
      dsimp only [U,V]
      rw [show (-((w:ℤ)-1)-2)-↑(d+2:ℕ)= -((w:ℤ)-1)-2-↑d-2 by omega]
      refine launch (i:=-((w:ℤ)-1)-2-↑d-1) (j:=-((w:ℤ)-1)-2-↑d-2) (B:=onsite N s (-((w:ℤ)-1)-2-↑d-1)) ?_ ?_ ?_ ?_
      · exact left_sa hN
      · exact left_eq (by omega)
      · exact left_extra hN hx (by omega) lo (by omega) u
      simpa only [zero_sub,norm_neg] using site_close (N:=N) hs
        (i:=-((w:ℤ)-1)-2-↑d-1) (y:=evolve (leftMid N s (-((w:ℤ)-1)-2-↑d) b) u x) (Commute.zero_right _)
  apply (left_edge hN hs hx (by omega) lo hi t).trans
  have g : leftMid N s (a+1) b = U (m+1) := by
    rw [show a+1 = -((w:ℤ)-1)-2-↑(m+1:ℕ) by omega]
  have g' : leftMid N s (a+2) b = U m := by rw [show a+2 = -((w:ℤ)-1)-2-(m:ℤ) by omega]
  have e : restricted N s a b = V (m+1) := by rw [show a = -((w:ℤ)-1)-2-↑(m+1:ℕ)-1 by omega]
  rw [g,g',e]
  have v := (p.span nx le_rfl).mid t
  have r := (p.span nx (d:=m) (by omega)).one t
  have c : distAt x (U m) (V (m+1)) t ≤
      distAt x (U m) (U (m+1)) t + distAt x (U (m+1)) (V (m+1)) t :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [show cost D (m+1) = 19/180*(D/(9/5)^m) by rw [cost,pow_succ];ring] at v
  rw [show cost D m = 19/100*(D/(9/5)^m) by rw [cost] ] at r
  have nn := (norm_nonneg x).trans nx
  linarith [show 0 ≤ D/(9/5)^m*exp (573/250*|t|) by positivity]

end Half

end
end Theory.KitaevStrict.JW.Stages
