import Kitaev.Stages.Launch

/-!
# Moving the right end

At the intermediate cut include the bond and the triple, delaying
the onsite term by one half step.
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

def rightMid (N : ℕ) [NeZero N] (s : ℝ) (a b : ℤ) :=
  restricted N s a (b+1) - onsite N s b

theorem right_eq (h : a+2 ≤ b) :
    rightMid N s a b - restricted N s a b = bond N s (b-1) + triple N (b-2) := by
  rw [rightMid,sub_right_comm,extend_right_one h]
  abel

theorem right_sa (hN : 2 < N) : IsSelfAdjoint (rightMid N s a b) :=
  (restricted_sa hN).sub (sa_site _)

theorem right_bond (hN : 2 < N) (hx : Off 0 (w+1) x) (ha : a ≤ -((w:ℤ)-1)-2)
    (hb : ((w:ℤ)-1)+3 ≤ b) (he : b+2 ≤ a+N) (t : ℝ) :
    Commute (bond N s b) (evolve (rightMid N s a b) t x) := by
  apply evolve_comm (right_sa hN)
  · have z := (bond_here (s:=s) b).right (bond_even _) (restricted_here (s:=s) (a:=a) (b:=b))
      le_rfl he
    have w := (bb (N:=N) (s:=s) b (b-1)).add_right
      (tb (i:=b-2) (by omega) (by omega)).symm
    rw [← right_eq (by omega : a+2 ≤ b)] at w
    simpa only [sub_add_cancel] using w.add_right z
  exact (bond_here b).right (bond_even _) ((inside_one hx).mono ha hb) le_rfl he

theorem right_step (hN : 2 < N) (hs : s ∈ Icc 0 (1/620)) (hx : Off 0 (w+1) x)
    (ha : a ≤ -((w:ℤ)-1)-2) (hb : ((w:ℤ)-1)+5 ≤ b) (he : b+2 ≤ a+N) (t : ℝ) :
    fluxAt x (restricted N s a b) (rightMid N s a b) t ≤
      311/620*distAt x (rightMid N s a (b-1)) (restricted N s a b) t +
      1/2*distAt x (restricted N s a (b-2)) (restricted N s a b) t := by
  rw [fluxAt,right_eq (by omega),br_add']
  apply (norm_add_le ..).trans
  apply add_le_add (bond_close hs (right_bond hN hx ha (by omega) (by omega) _))
  exact triple_close ((triple_here _).right (triple_even _)
    (restricted_here.flow ((inside_one hx).mono ha (by omega)) (restricted_sa hN) _) le_rfl (by omega))

theorem right_extra (hN : 2 < N) (hx : Off 0 (w+1) x)
    (ha : a ≤ -((w:ℤ)-1)-2) (hb : ((w:ℤ)-1)+3 ≤ b) (he : b+2 ≤ a+N) (t : ℝ) :
    br (restricted N s a (b+2)-rightMid N s a b) (evolve (restricted N s a b) t x) =
      br (triple N (b-1)) (evolve (restricted N s a b) t x) := by
  have y : Within a b (evolve (restricted N s a b) t x) :=
    restricted_here.flow ((inside_one hx).mono ha (by omega)) (restricted_sa hN) _
  have h : restricted N s a (b+2)-rightMid N s a b =
      onsite N s (b+1)+bond N s b+triple N (b-1)+onsite N s b := by
    rw [rightMid,sub_sub_eq_add_sub,show b+2=b+1+1 by omega,add_sub_right_comm,
      extend_right_one (by omega),show b+1-1=b by omega,show b+1-2=b-1 by omega]
  rw [h,br_add',br_add',br_add',
    br_eq ((site_here _).right (site_even _) y (by omega) (by omega)),
    br_eq ((bond_here _).right (bond_even _) y le_rfl (by omega)),
    br_eq ((site_here _).right (site_even _) y le_rfl (by omega)),zero_add,zero_add,add_zero]

set_option maxHeartbeats 680000 in
theorem right_travel (hn : 4 < N) (hs : s ∈ Icc 0 (1/620)) (hx : Off 0 (w+1) x)
    (nx : ‖x‖ ≤ D) (lo : a ≤ -((w:ℤ)-1)-2) (hi : b+2 ≤ a+N) (hb : b=((w:ℤ)-1)+m+5) (t : ℝ) :
    ‖br (restricted N s a (b+2)-restricted N s a b) (evolve (restricted N s a b) t x)‖ ≤
      573/250 * (19/250*(D/(9/5)^m)*Real.exp (573/250*|t|)) := by
  have hN : 2 < N := by omega
  let U (d : ℕ) := restricted N s a (((w:ℤ)-1)+3+d)
  let V (d : ℕ) := rightMid N s a (((w:ℤ)-1)+3+d)
  have p : Track x U V (m+2) := by
    refine ⟨fun _ => restricted_sa hN,fun _ => right_sa hN,?_,?_,?_,?_,?_⟩
    · intro d hd u y
      dsimp only [U,V,rightMid]
      rw [show ((w:ℤ)-1)+3+↑(d+1:ℕ)=(((w:ℤ)-1)+3)+d+1 by omega,sub_sub_cancel]
      exact site_close hs ((site_here _).right (site_even _)
        (restricted_here.flow ((inside_one hx).mono lo (by omega)) (restricted_sa hN) _) le_rfl (by omega))
    · intro d hd u
      dsimp only [U,V]
      rw [show (((w:ℤ)-1)+3)+↑(d+1:ℕ)=((w:ℤ)-1)+3+↑(d+2:ℕ)-1 by omega,
        show (((w:ℤ)-1)+3)+↑d=((w:ℤ)-1)+3+↑(d+2:ℕ)-2 by omega]
      exact right_step hN hs hx lo (by omega) (by omega) u
    · intro d hd u
      dsimp only [U,V]
      rw [show (((w:ℤ)-1)+3)+↑(d+1:ℕ)=((w:ℤ)-1)+3+↑(d+2:ℕ)-1 by omega,
        show (((w:ℤ)-1)+3)+↑d=((w:ℤ)-1)+3+↑(d+2:ℕ)-2 by omega,
        show (((w:ℤ)-1)+3)+↑(d+2+2:ℕ)=((w:ℤ)-1)+3+↑(d+2:ℕ)+2 by omega]
      refine double_flux hn (K:=rightMid N s a (((w:ℤ)-1)+3+↑(d+2:ℕ)))
        (i:=((w:ℤ)-1)+3+↑(d+2:ℕ)-2) (j:=((w:ℤ)-1)+3+↑(d+2:ℕ)-1)
        (B:=bond N s (((w:ℤ)-1)+3+↑(d+2:ℕ)-1)) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
      · exact right_eq (by omega)
      · exact right_extra hN hx lo (by omega) (by omega) u
      · exact bond_close hs (right_bond hN hx lo (by omega) (by omega) _)
      · exact (triple_here _).right (triple_even _)
          (restricted_here.flow ((inside_one hx).mono lo (by omega)) (restricted_sa hN) _) le_rfl (by omega)
      · exact (triple_here _).right (triple_even _)
          (restricted_here.flow ((inside_one hx).mono lo (by omega)) (restricted_sa hN) _) (by omega) (by omega)
      · exact (triple_here _).right (triple_even _)
          (restricted_here.flow ((inside_one hx).mono lo (by omega)) (restricted_sa hN) _) le_rfl (by omega)
    · intro hd u
      dsimp only [U,V]
      rw [show ((w:ℤ)-1)+3+↑(3:ℕ) = ((w:ℤ)-1)+3+↑(1:ℕ)+2 by omega]
      refine launch_next (i:=((w:ℤ)-1)+3+↑(1:ℕ)-2) (j:=((w:ℤ)-1)+3+↑(1:ℕ)-1)
        (B:=bond N s (((w:ℤ)-1)+3+↑(1:ℕ)-1)) ?_ ?_ ?_ ?_ ?_
      · exact restricted_sa hN
      · exact right_eq (by omega)
      · exact right_extra hN hx lo (by omega) (by omega) u
      · rw [show ((w:ℤ)-1)+3+↑(1:ℕ)-1=((w:ℤ)-1)+3+↑(0:ℕ) by omega]
        exact bond_close hs (right_bond hN hx lo (by omega) (by omega) _)
      · exact (triple_here _).right (triple_even _)
          (restricted_here.flow ((inside_one hx).mono lo (by omega)) (restricted_sa hN) _) (by omega) (by omega)
    · intro d hd u
      dsimp only [U,V]
      rw [show (((w:ℤ)-1)+3)+↑(d+2:ℕ)=((w:ℤ)-1)+3+↑d+2 by omega]
      refine launch (i:=((w:ℤ)-1)+3+↑d-2) (j:=((w:ℤ)-1)+3+↑d-1) (B:=bond N s (((w:ℤ)-1)+3+↑d-1)) ?_ ?_ ?_ ?_
      · exact restricted_sa hN
      · exact right_eq (by omega)
      · exact right_extra hN hx lo (by omega) (by omega) u
      simpa only [zero_sub,norm_neg] using bond_close (N:=N) hs
        (i:=((w:ℤ)-1)+3+↑d-1) (y:=evolve (restricted N s a (((w:ℤ)-1)+3+↑d)) u x) (Commute.zero_right _)
  have f := (p.at_two nx le_rfl (p.span nx (by omega)) (p.span nx (by omega)) t).2
  rw [show b+2=((w:ℤ)-1)+3+↑(m+2+2:ℕ) by omega,show b=((w:ℤ)-1)+3+↑(m+2:ℕ) by omega]
  apply f.trans
  rw [show cost D (m+2)=19/324*(D/(9/5)^m) by rw [cost,pow_add];ring]
  have nn := (norm_nonneg x).trans nx
  linarith [show 0 ≤ D/(9/5)^m*exp (573/250*|t|) by positivity]

end Half

end
end Theory.KitaevStrict.JW.Stages
