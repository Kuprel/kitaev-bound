import Kitaev.Gap.RingF
import Kitaev.Gap.Form

/-! A function with an empty run is a function on the chain behind the run. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Ring
open Finset Theory.ManyBitPauli KitaevPauli KitaevPauli.Ring
open KitaevCut.Window (sgnb)
open KitaevGap.Window (En hh ss sl Up Dn two_bit)
open scoped Fin.CommRing
noncomputable section

variable {N : ℕ} [NeZero N]

/-- `r` empty sites from `j` on, then a chain given by its spins. -/
def cfg (r : ℕ) (j : Fin N) (t : ℕ) : Bits N := fun i =>
  if (i-j).val < r then 1 else if t.testBit ((i-j).val-r) = t.testBit ((i-j).val-r+1) then 1 else 0

variable {r : ℕ} {j : Fin N} {t s : ℕ}

theorem val_from (j : Fin N) {p : ℕ} (hp : p < N) : (j + (p : Fin N) - j).val = p := by
  rw [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hp]
theorem from_val (j i : Fin N) : j + (((i-j).val : ℕ) : Fin N) = i := by
  rw [Fin.cast_val_eq_self]; ring

/-- The site after the last one. -/
theorem wrap {p : ℕ} (h : p+1 = N) : ((p : ℕ) : Fin N) + 1 = 0 := by
  have : ((p+1 : ℕ) : Fin N) = 0 := by
    refine Fin.ext ?_
    rw [Fin.val_natCast, h, Nat.mod_self, Fin.val_zero]
  rwa [Nat.cast_add, Nat.cast_one] at this

theorem cfg_lo {p : ℕ} (hN : r ≤ N) (hp : p < r) : cfg r j t (j + (p : Fin N)) = 1 := by
  rw [cfg, val_from j (by omega), if_pos hp]
theorem cfg_hi {q : ℕ} (hq : r+q < N) :
    cfg r j t (j + ((r+q : ℕ) : Fin N)) = if t.testBit q = t.testBit (q+1) then 1 else 0 := by
  rw [cfg, val_from j hq, if_neg (by omega), Nat.add_sub_cancel_left]

theorem cfg_run (hN : r ≤ N) : run r j (cfg r j t) = 1 := by
  rw [run, if_pos fun p hp => cfg_lo hN hp]

theorem cfg_Ls {q : ℕ} (hq : r+q < N) : Ls (cfg r j t) (j + ((r+q : ℕ) : Fin N)) = ss t (q+1) := by
  rw [Ls, cfg_hi hq, ss, sgnb, sgnb, Nat.add_sub_cancel]
  cases t.testBit q <;> cases t.testBit (q+1) <;> simp [z]

theorem cfg_Lo {p : ℕ} (hN : r ≤ N) (hp : p < r) : Ls (cfg r j t) (j + (p : Fin N)) = 1 := by
  rw [Ls, cfg_lo hN hp, z]; simp

theorem run_sites {x : Bits N} (h : run r j x = 1) {p : ℕ} (hp : p < r) :
    x (j + (p : Fin N)) = 1 := by
  rw [run] at h
  split_ifs at h with c
  · exact c p hp
  · norm_num at h

theorem cfg_inj (ht : t < 2^(N-r+1)) (hs : s < 2^(N-r+1)) (et : t % 2 = 0) (es : s % 2 = 0)
    (h : cfg r j t = cfg r j s) : t = s := by
  have b : ∀ q, q ≤ N-r → t.testBit q = s.testBit q := by
    intro q
    induction q with
    | zero => intro _; rw [Nat.testBit_zero, Nat.testBit_zero, et, es]
    | succ q ih =>
      intro hq
      have i := ih (by omega)
      have := congrFun h (j + ((r+q : ℕ) : Fin N))
      rw [cfg_hi (by omega), cfg_hi (by omega), i] at this
      cases a : s.testBit q <;> cases b : t.testBit (q+1) <;> cases c : s.testBit (q+1) <;> simp_all
  refine Nat.eq_of_testBit_eq fun q => ?_
  rcases Nat.lt_or_ge (N-r) q with c | c
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) c)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) c))]
  · exact b q c

/-- The spins of a configuration. -/
def spn (r : ℕ) (j : Fin N) (x : Bits N) : ℕ → Bool
  | 0 => false
  | q+1 => xor (spn r j x q) (decide (x (j + ((r+q : ℕ) : Fin N)) = 0))

theorem cfg_surj (hN : r ≤ N) {x : Bits N} (h : run r j x = 1) :
    ∃ t < 2^(N-r+1), t % 2 = 0 ∧ cfg r j t = x := by
  refine ⟨Nat.ofBits fun q : Fin (N-r+1) => spn r j x q, Nat.ofBits_lt_two_pow _, ?_, ?_⟩
  · have := Nat.testBit_ofBits_lt (fun q : Fin (N-r+1) => spn r j x q) 0 (by omega)
    rw [Nat.testBit_zero] at this
    simp only [spn, decide_eq_false_iff_not] at this
    omega
  · funext i
    have hi := (i-j).isLt
    rcases Nat.lt_or_ge (i-j).val r with c | c
    · have e := run_sites h c
      rw [from_val] at e
      rw [cfg, if_pos c, e]
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le c
      rw [cfg, if_neg (by omega), hq, Nat.add_sub_cancel_left, Nat.testBit_ofBits_lt _ _ (by omega),
          Nat.testBit_ofBits_lt _ _ (by omega)]
      have k1 : spn r j x (q+1) = xor (spn r j x q) (decide (x i = 0)) := by
        rw [spn, ← hq, from_val]
      have : x i = 0 ∨ x i = 1 := by omega
      show (if spn r j x q = spn r j x (q+1) then (1 : Fin 2) else 0) = x i
      rw [k1]
      rcases this with a | a <;> rw [a] <;> cases spn r j x q <;> simp

/-- Sums over configurations with an empty run. -/
theorem sum_cfg (hN : r ≤ N) (j : Fin N) (F : Bits N → ℝ) :
    ∑ x, run r j x * F x = ∑ t ∈ range (2^(N-r+1)), if t % 2 = 0 then F (cfg r j t) else 0 := by
  rw [← sum_filter]
  have e : ∑ x, run r j x * F x = ∑ x with run r j x = 1, F x := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rcases run_or r j x with h | h <;> rw [h] <;> simp
  rw [e]
  symm
  refine sum_nbij (cfg r j) (fun t ht => ?_) (fun t ht s hs h => ?_) (fun x hx => ?_) fun _ _ => rfl
  · exact mem_filter.2 ⟨mem_univ _, cfg_run hN⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hs)
    exact cfg_inj (mem_range.1 h1) (mem_range.1 h3) h2 h4 h
  · obtain ⟨t, h1, h2, h3⟩ := cfg_surj hN (mem_filter.1 (mem_coe.1 hx)).2
    exact ⟨t, mem_coe.2 (mem_filter.2 ⟨mem_range.2 h1, h2⟩), h3⟩

theorem site_ne (j : Fin N) {a b : ℕ} (ha : a < N) (hb : b < N) (h : a ≠ b) :
    j + (a : Fin N) ≠ j + (b : Fin N) := fun H => h (by
  have := congrArg Fin.val (add_left_cancel H)
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

theorem cfg_flip {k : ℕ} (hk : r+k+1 < N) :
    pairFlip (j + ((r+k : ℕ) : Fin N)) (cfg r j t) = cfg r j (t ^^^ ((2:ℕ) <<< k)) := by
  have v : ∀ q < N, ∀ i : Fin N, i = j + (q : Fin N) ↔ (i-j).val = q := fun q hq i => by
    constructor
    · rintro rfl; exact val_from j hq
    · intro h; rw [← h, from_val]
  funext i
  have h0 := v (r+k) (by omega) i
  have h1 : i = j + ((r+k : ℕ) : Fin N) + 1 ↔ (i-j).val = r+k+1 := by
    rw [← v (r+k+1) hk i, Nat.cast_add (r+k) 1, Nat.cast_one, add_assoc]
  rw [pairFlip, Ring.flip, Ring.flip]
  simp only [h0, h1, cfg, Nat.testBit_xor, two_bit]
  generalize (i-j).val = p
  rcases Nat.lt_or_ge p r with c | c
  · have c1 : p ≠ r+k := by omega
    have c2 : p ≠ r+k+1 := by omega
    simp [c, c1, c2]
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le c
    have c0 : ¬ r+q < r := by omega
    simp only [c0, if_false, Nat.add_sub_cancel_left]
    rcases Nat.lt_trichotomy q k with d | rfl | d
    · have d1 : q ≠ k := by omega
      have d2 : q ≠ k+1 := by omega
      have d3 : r+q ≠ r+k := by omega
      have d4 : r+q ≠ r+k+1 := by omega
      simp [d1, d2, d4]
    · cases t.testBit q <;> cases t.testBit (q+1) <;> simp
    · by_cases d2 : q = k+1
      · subst d2
        have d3 : k+1 ≠ k := by omega
        have d4 : r+(k+1) = r+k+1 := by ring
        have d5 : r+k+1 ≠ r+k := by omega
        simp only [d4, if_true, d5, if_false]
        cases t.testBit (k+1) <;> cases t.testBit (k+1+1) <;> simp
      · have d1 : q ≠ k := by omega
        have d3 : r+q ≠ r+k := by omega
        have d4 : r+q ≠ r+k+1 := by omega
        simp [d1, d2, d4]

/-- A flip inside the run destroys it. -/
theorem run_hit {x : Bits N} (hN : 2 ≤ N) (h : run r j x = 1) (k : Fin N) {p : ℕ} (hp : p < r)
    (e : j + (p : Fin N) = k ∨ j + (p : Fin N) = k+1) :
    run r j (pairFlip k x) = 0 := by
  have a := run_sites h hp
  have ne : k ≠ k+1 := by
    have := site_ne k (a := 0) (b := 1) (by omega) (by omega) (by norm_num)
    simpa using this
  rw [run, if_neg]
  intro H
  have b := H p hp
  rw [pairFlip] at b
  rcases e with e | e
  · rw [e, flip_other ne, ← e] at b
    simp only [Ring.flip, e, if_true] at b
    rw [← e, a] at b; exact absurd b (by decide)
  · rw [e] at b a
    simp only [Ring.flip, if_true, if_neg ne.symm, a] at b
    exact absurd b (by decide)

/-- The chain has an odd number of particles. -/
theorem cfg_neg (hN : r ≤ N) (et : t % 2 = 0) : negative (cfg r j t) ↔ t.testBit (N-r) = true := by
  have e : paritySign (cfg r j t) = sgnb t (N-r) := by
    have p1 : paritySign (cfg r j t) = ∏ i, Ls (cfg r j t) i := rfl
    have p2 : ∏ i, Ls (cfg r j t) i = ∏ p ∈ range N, Ls (cfg r j t) (j + (p : Fin N)) := by
      rw [← Fin.prod_univ_eq_prod_range (fun p => Ls (cfg r j t) (j + (p : Fin N)))]
      refine (Fintype.prod_equiv (Equiv.addLeft j) _ _ fun i => ?_).symm
      rw [Equiv.coe_addLeft, Fin.cast_val_eq_self]
    have p3 : ∀ m, r+m ≤ N → ∏ p ∈ range (r+m), Ls (cfg r j t) (j + (p : Fin N)) = sgnb t m := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [add_zero, prod_congr rfl fun p hp => cfg_Lo hN (mem_range.1 hp), prod_const_one, sgnb,
            Nat.testBit_zero, et]
        simp
      | succ m ih =>
        intro hm
        rw [← add_assoc, prod_range_succ, ih (by omega), cfg_Ls (by omega), ss, Nat.add_sub_cancel,
            ← mul_assoc, KitaevGap.Window.sgnb_sq, one_mul]
    rw [p1, p2, ← p3 (N-r) (by omega), Nat.add_sub_cancel' hN]
  rw [negative, e, sgnb]
  cases t.testBit (N-r) <;> norm_num

/-- The function on the spins of the chain. -/
def chi (r : ℕ) (j : Fin N) (f : Bits N → ℝ) (t : ℕ) :
    ℝ := if t % 2 = 0 ∧ t.testBit (N-r) = true then f (cfg r j t) else 0

variable {f : Bits N → ℝ}

theorem chi_up : Up (chi r j f) := fun x h => if_neg fun c => by omega
theorem chi_dn : Dn (N-r+1) (chi r j f) := fun x h => if_neg fun c => by
  rw [Nat.add_sub_cancel] at h
  rw [Nat.testBit_lt_two_pow h] at c; exact absurd c.2 (by decide)

theorem chi_eq (hN : r ≤ N) (hf : ∀ x, ¬ negative x → f x = 0) (et : t % 2 = 0) :
    chi r j f t = f (cfg r j t) := by
  rw [chi]
  by_cases h : t.testBit (N-r) = true
  · rw [if_pos ⟨et, h⟩]
  · rw [if_neg fun c => h c.2, hf _ fun c => h ((cfg_neg hN et).1 c)]

theorem chi_sum (hN : r ≤ N) (hf : ∀ x, ¬ negative x → f x = 0) :
    ∑ t ∈ range (2^(N-r+1)), chi r j f t^2 = ∑ x, run r j x * f x^2 := by
  rw [sum_cfg hN]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rw [chi_eq hN hf h]
  · rw [chi_up t (by omega)]; norm_num

/-- **The energy of a cut function.** -/
theorem EF_cut (h1 : 1 ≤ r) (hN : r+2 ≤ N) (g : ℝ) (hf : ∀ x, ¬ negative x → f x = 0) :
    EF g (fun x => run r j x * f x) = ((r:ℝ)-1)*(g-1)^2 * ∑ x,
    run r j x * f x^2 + En g (N-r+1) (chi r j f) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have G : ∀ i, ∑ x, ((g - Ls x i)^2 * (run (r+1) j x * f x)^2
      - 2*(g - Ls x i) * (run (r+1) j x * f x * (run (r+1) j (pairFlip (i+1) x) * f
      (pairFlip (i+1) x)))) =
      ∑ t ∈ range (2^(N-(r+1)+1)), if t % 2 = 0 then (g - Ls (cfg (r+1) j t) i)^2 * f
          (cfg (r+1) j t)^2 - 2*(g - Ls (cfg (r+1) j t) i) *
        (f (cfg (r+1) j t) * (run (r+1) j (pairFlip (i+1) (cfg (r+1) j t)) * f
            (pairFlip (i+1) (cfg (r+1) j t)))) else 0 := by
    intro i
    rw [← sum_cfg (by omega) j fun x => (g - Ls x i)^2 * f x^2
        - 2*(g - Ls x i) * (f x * (run (r+1) j (pairFlip (i+1) x) * f (pairFlip (i+1) x)))]
    refine sum_congr rfl fun x _ => ?_
    rcases run_or (r+1) j x with h | h <;> rw [h] <;> ring
  have cr : ∀ t, run (r+1) j (cfg (r+1) j t) = 1 := fun t => cfg_run (by omega)
  have sm : ∑ x, run (r+1) j x * f x^2 = ∑ t ∈ range (2^(N-(r+1)+1)), chi (r+1) j f t^2 :=
    (chi_sum (by omega) hf).symm
  have od : ∀ t, ¬ t % 2 = 0 → chi (r+1) j f t = 0 := fun t h => chi_up t (by omega)
  rw [EF, sum_from j, sum_congr rfl fun p _ => G _]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ N by omega)
  have hm' : N-(r+1) = m := by omega
  rw [show range N = range (r+(m+1)) by rw [hm]; congr 1; ring, sum_range_add, sum_range_succ, En,
      show N-(r+1)+1-1 = m by omega, sm]
  have a : ∀ p ∈ range r, (∑ t ∈ range (2^(N-(r+1)+1)), if t % 2
      = 0 then (g - Ls (cfg (r+1) j t) (j + (p : Fin N)))^2 * f (cfg (r+1) j t)^2
      - 2*(g - Ls (cfg (r+1) j t) (j + (p : Fin N))) *
        (f (cfg (r+1) j t) * (run (r+1) j (pairFlip (j + (p : Fin N) + 1) (cfg (r+1) j t)) * f
            (pairFlip (j + (p : Fin N) + 1) (cfg (r+1) j t)))) else 0) =
      (g-1)^2 * ∑ t ∈ range (2^(N-(r+1)+1)), chi (r+1) j f t^2 := by
    intro p hp
    have hp := mem_range.1 hp
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [cfg_Lo (by omega) (by omega), chi_eq (by omega) hf h,
        run_hit (by omega) (cr t) _ (p := p+1) (by omega) (Or.inl (by push_cast; ring))]; ring
    · rw [od t h]; ring
  have sL : ∀ t k, t % 2 = 0 → k ≤ m → Ls (cfg (r+1) j t) (j + ((r+k : ℕ) : Fin N)) = sl t k := by
    intro t k et hk
    rcases k with _ | k
    · rw [add_zero, cfg_Lo (by omega) (by omega), sl, if_pos rfl]
    · rw [show r+(k+1) = r+1+k by ring, cfg_Ls (by omega), sl, if_neg (by omega)]
  have b : ∀ k ∈ range m, (∑ t ∈ range (2^(N-(r+1)+1)), if t % 2
      = 0 then (g - Ls (cfg (r+1) j t) (j + ((r+k : ℕ) : Fin N)))^2 * f (cfg (r+1) j t)^2
      - 2*(g - Ls (cfg (r+1) j t) (j + ((r+k : ℕ) : Fin N))) *
        (f (cfg (r+1) j t) * (run (r+1) j (pairFlip (j + ((r+k : ℕ) : Fin N) + 1) (cfg (r+1) j t))
            * f (pairFlip (j + ((r+k : ℕ) : Fin N) + 1) (cfg (r+1) j t)))) else 0) =
      hh g (N-(r+1)+1) k (chi (r+1) j f) := by
    intro k hk
    have hk := mem_range.1 hk
    rw [hh]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [sL t k h (by omega), chi_eq (by omega) hf h]
      have ek : j + ((r+k : ℕ) : Fin N) + 1 = j + ((r+1+k : ℕ) : Fin N) := by push_cast; ring
      rcases Nat.lt_or_ge (k+1) m with c | c
      · have e2 : (t ^^^ ((2:ℕ) <<< k)) % 2 = 0 := by
          have := Nat.testBit_xor (x := t) (y := (2:ℕ) <<< k) (i := 0)
          rw [two_bit, Nat.testBit_zero, Nat.testBit_zero, h] at this
          simp only [decide_eq_false (show ¬ 0 = k+1 by omega)] at this
          simpa using this
        rw [ek, cfg_flip (by omega), cr, one_mul, chi_eq (by omega) hf e2]
      · have z0 : f (cfg (r+1) j t) * chi (r+1) j f (t ^^^ ((2:ℕ) <<< k)) = 0 := by
          by_cases c1 : t.testBit (N-(r+1)) = true
          · have : chi (r+1) j f (t ^^^ ((2:ℕ) <<< k)) = 0 := if_neg fun d => by
              rw [Nat.testBit_xor, two_bit, c1, decide_eq_true (by omega)] at d
              exact absurd d.2 (by decide)
            rw [this, mul_zero]
          · rw [hf _ fun d => c1 ((cfg_neg (by omega) h).1 d), zero_mul]
        have z1 : run (r+1) j (pairFlip (j + ((r+k : ℕ) : Fin N) + 1) (cfg (r+1) j t)) = 0 := by
          refine run_hit (by omega) (cr t) _ (p := 0) (by omega) (Or.inr ?_)
          rw [ek, add_assoc, wrap (p := r+1+k) (by omega), Nat.cast_zero]
        rw [z0, z1]; ring
    · rw [od t h]; ring
  have c : (∑ t ∈ range (2^(N-(r+1)+1)), if t % 2 = 0 then
      (g - Ls (cfg (r+1) j t) (j + ((r+m : ℕ) : Fin N)))^2 * f (cfg (r+1) j t)^2
      - 2*(g - Ls (cfg (r+1) j t) (j + ((r+m : ℕ) : Fin N))) *
        (f (cfg (r+1) j t) * (run (r+1) j (pairFlip (j + ((r+m : ℕ) : Fin N) + 1) (cfg (r+1) j t))
            * f (pairFlip (j + ((r+m : ℕ) : Fin N) + 1) (cfg (r+1) j t)))) else 0) =
      ∑ t ∈ range (2^(N-(r+1)+1)), (g - sl t m)^2 * chi (r+1) j f t^2 := by
    refine sum_congr rfl fun t _ => ?_
    split_ifs with h
    · have z1 : run (r+1) j (pairFlip (j + ((r+m : ℕ) : Fin N) + 1) (cfg (r+1) j t)) = 0 := by
        refine run_hit (by omega) (cr t) _ (p := 0) (by omega) (Or.inl ?_)
        rw [add_assoc, wrap (p := r+m) (by omega), Nat.cast_zero]
      rw [sL t m h le_rfl, chi_eq (by omega) hf h, z1]; ring
    · rw [od t h]; ring
  rw [sum_congr rfl a, sum_congr rfl b, c, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

end
end Theory.KitaevGap.Ring
