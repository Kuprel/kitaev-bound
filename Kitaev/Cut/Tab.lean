import Kitaev.Cut.BaseTab
import Kitaev.Cut.PackSound

/-! From the packed kernel checks to statements about all cells. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Pack
open Finset hiding val

theorem ev2 {F : ℕ → ℕ → Bool} {m n : ℕ} (h : every (fun p => every (F p) n) m = true) : ∀ p < m, ∀ s < n, F p s = true :=
  fun p hp => every_eq.1 (every_eq.1 h p hp)

theorem chunks1 {F : ℕ → Bool} (h0 : every (fun p => F (Nat.add 0 p)) 25 = true) (h1 : every (fun p => F (Nat.add 25 p)) 25 = true)
    (h2 : every (fun p => F (Nat.add 50 p)) 25 = true) (h3 : every (fun p => F (Nat.add 75 p)) 25 = true) (h4 : every (fun p => F (Nat.add 100 p)) 25 = true)
    (h5 : every (fun p => F (Nat.add 125 p)) 25 = true) (h6 : every (fun p => F (Nat.add 150 p)) 25 = true) (h7 : every (fun p => F (Nat.add 175 p)) 25 = true) :
    ∀ p < 200, F p = true := by
  have k : ∀ a : ℕ, every (fun p => F (Nat.add a p)) 25 = true → ∀ p, a ≤ p → p < a+25 → F p = true := fun a h p h1 h2 => by
    have : F (a+(p-a)) = true := every_eq.1 h (p-a) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  intro p hp
  rcases Nat.lt_or_ge p 25 with c | c
  · exact k 0 h0 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 50 with c | c
  · exact k 25 h1 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 75 with c | c
  · exact k 50 h2 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 100 with c | c
  · exact k 75 h3 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 125 with c | c
  · exact k 100 h4 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 150 with c | c
  · exact k 125 h5 p (by omega) (by omega)
  rcases Nat.lt_or_ge p 175 with c | c
  · exact k 150 h6 p (by omega) (by omega)
  · exact k 175 h7 p (by omega) (by omega)

theorem chunks {F : ℕ → ℕ → Bool} (h0 : every (fun p => every (F (Nat.add 0 p)) 200) 25 = true) (h1 : every (fun p => every (F (Nat.add 25 p)) 200) 25 = true)
    (h2 : every (fun p => every (F (Nat.add 50 p)) 200) 25 = true) (h3 : every (fun p => every (F (Nat.add 75 p)) 200) 25 = true)
    (h4 : every (fun p => every (F (Nat.add 100 p)) 200) 25 = true) (h5 : every (fun p => every (F (Nat.add 125 p)) 200) 25 = true)
    (h6 : every (fun p => every (F (Nat.add 150 p)) 200) 25 = true) (h7 : every (fun p => every (F (Nat.add 175 p)) 200) 25 = true) :
    ∀ p < 200, ∀ s < 200, F p s = true :=
  fun p hp => every_eq.1 (chunks1 (F := fun p => every (F p) 200) h0 h1 h2 h3 h4 h5 h6 h7 p hp)

theorem rows_ok {R : Code} {MK : ℕ} (e : MK = pk (fun _ => 2^17-1) 200) (h : every (fun p => small MK (R p)) 200 = true) : ∀ s < 200, Row 200 (R s) :=
  fun s hs => small_sound (e ▸ every_eq.1 h s hs)

theorem cap_ok {R : Code} {HO CP : ℕ} (e : HO = pk (fun _ => 2^31) 200) (e' : CP = pk (fun _ => 104857) 200) (r : ∀ s < 200, Row 200 (R s))
    (h : every (fun p => lane HO (R p) CP) 200 = true) : ∀ m < 200, ∀ q < 200, dig (R m) q ≤ 104857 := by
  intro m hm q hq
  have h : lane HO (R m) CP = true := every_eq.1 h m hm
  rw [e, e', ← unpack (R m) 200 (r m hm).1] at h
  exact lane_sound (fun i hi => ((r m hm).2 i hi).trans (by norm_num)) (fun _ _ => by norm_num) h q hq

end Theory.KitaevCut.Pack
