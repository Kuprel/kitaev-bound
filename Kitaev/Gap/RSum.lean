import Kitaev.Cut.Noise
import Kitaev.PeriodicRows

/-! Functions on the configurations of a ring, seen from every site. A window at the site `j`
becomes a window at the
first bits of a word, and sums over all sites do not notice a shift. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Ring
open Finset Theory.ManyBitPauli KitaevPauli KitaevPauli.Ring
open KitaevCut.Window
open scoped Fin.CommRing
noncomputable section

variable {N : ℕ} [NeZero N]

/-- The configuration of a word seen from the site `j`: bit `p` is the site `j+p`, a set bit is an
occupied site. -/
def dec (j : Fin N) (t : ℕ) : Bits N := fun i => if t.testBit (i-j).val then 0 else 1

theorem dec_inj (j : Fin N) {t s : ℕ} (ht : t < 2^N) (hs : s < 2^N) (h : dec j t = dec j s) :
    t = s := by
  refine Nat.eq_of_testBit_eq fun p => ?_
  rcases Nat.lt_or_ge p N with hp | hp
  · have := congrFun h (j + ⟨p, hp⟩)
    simp only [dec, add_sub_cancel_left] at this
    cases a : t.testBit p <;> cases b : s.testBit p <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) hp)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hp))]

theorem sum_dec (j : Fin N) (h : Bits N → ℝ) : ∑ t ∈ range (2^N), h (dec j t) = ∑ x, h x := by
  have inj : Set.InjOn (dec j) (range (2^N) : Finset ℕ) := fun t ht s hs e =>
    dec_inj j (mem_range.1 (mem_coe.1 ht)) (mem_range.1 (mem_coe.1 hs)) e
  have im : (range (2^N)).image (dec j) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn inj, card_range]
    simp [Bits]
  rw [← im, sum_image inj]

/-- The value `L` of a site. -/
def Ls (x : Bits N) (i : Fin N) : ℝ := -z (x i)

theorem Ls_dec (j : Fin N) (t : ℕ) {p : ℕ} (hp : p < N) :
    Ls (dec j t) (j + (p : Fin N)) = sgnb t p := by
  rw [Ls, dec, sgnb, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hp]
  split_ifs <;> simp [z]

theorem three_bit (p q : ℕ) : (3 <<< p).testBit q = decide (q = p ∨ q = p+1) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : p ≤ q
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, decide_eq_true (by omega : p + m ≥ p), Bool.true_and]
    rcases m with _ | _ | m
    · simp
    · simp [show Nat.testBit 3 1 = true by decide]
    · rw [decide_eq_false (by omega)]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 3 < 2^2)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · rw [decide_eq_false (by omega : ¬ (q ≥ p)), Bool.false_and, decide_eq_false (by omega)]

theorem dec_flip (j : Fin N) (t : ℕ) {p : ℕ} (hp : p+1 < N) :
    dec j (t ^^^ (3 <<< p)) = pairFlip (j + (p : Fin N)) (dec j t) := by
  have v : ∀ q < N, ∀ i : Fin N, i = j + (q : Fin N) ↔ (i-j).val = q := fun q hq i => by
    have e : ((q : ℕ) : Fin N).val = q := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hq]
    constructor
    · rintro rfl; rw [add_sub_cancel_left, e]
    · intro h; rw [← sub_eq_iff_eq_add']; exact Fin.ext (h.trans e.symm)
  funext i
  have h0 := v p (by omega) i
  have h1 : i = j + (p : Fin N) + 1 ↔ (i-j).val = p+1 := by
    rw [← v (p+1) hp i, Nat.cast_add, Nat.cast_one, add_assoc]
  rw [pairFlip, Theory.KitaevPauli.Ring.flip, Theory.KitaevPauli.Ring.flip]
  simp only [h0, h1, dec, Nat.testBit_xor, three_bit]
  generalize (i-j).val = q
  rcases Nat.lt_trichotomy q p with c | rfl | c
  · have c1 : q ≠ p := by omega
    have c2 : q ≠ p+1 := by omega
    simp [c1, c2]
  · cases t.testBit q <;> simp
  · have c1 : q ≠ p := by omega
    by_cases c2 : q = p+1
    · subst c2; cases t.testBit (p+1) <;> simp
    · simp [c1, c2]

/-- A function seen from the site `j`. -/
def fr (f : Bits N → ℝ) (j : Fin N) : ℕ → ℝ := fun t => f (dec j t)

/-- One step around the ring. -/
def rot (n t : ℕ) : ℕ := t/2^(n-1) + 2*(t%2^(n-1))

theorem rot_bit {n t q : ℕ} (hn : 0 < n) (ht : t < 2^n) (hq : q < n) :
    (rot n t).testBit q = t.testBit (if q = 0 then n-1 else q-1) := by
  have hd : t/2^(n-1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ', Nat.sub_add_cancel hn]; exact ht
  have hm : t%2^(n-1) < 2^(n-1) := Nat.mod_lt _ (by positivity)
  rw [rot, add_comm, show 2*(t%2^(n-1)) = 2^1*(t%2^(n-1)) by ring,
      Nat.testBit_two_pow_mul_add _ (by simpa using hd)]
  rcases q with _ | q
  · rw [if_pos (by norm_num), if_pos rfl]
    have : t/2^(n-1) = (t.testBit (n-1)).toNat := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hd]
      clear hm
      generalize t/2^(n-1) = q at hd ⊢
      interval_cases q <;> simp
    rw [this]; cases t.testBit (n-1) <;> rfl
  · rw [if_neg (Nat.not_lt.2 (Nat.succ_le_succ (Nat.zero_le q))), if_neg (Nat.succ_ne_zero q),
        Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]

theorem fr_succ (f : Bits N → ℝ) (j : Fin N) {t : ℕ} (ht : t < 2^N) :
    fr f (j+1) t = fr f j (rot N t) := by
  have hN : 0 < N := NeZero.pos N
  rw [fr, fr]; congr 1; funext i
  rw [dec, dec, rot_bit hN ht (i-j).isLt]
  have : (i-(j+1)).val = if (i-j).val = 0 then N-1 else (i-j).val-1 := by
    rw [show i-(j+1) = (i-j)-1 by ring]
    split_ifs with h
    · rw [show i-j = 0 from Fin.ext (by rw [h]; rfl), zero_sub]
      rcases Nat.eq_or_lt_of_le (show 1 ≤ N from hN) with h1 | h1
      · subst h1; exact Nat.lt_one_iff.1 (Fin.isLt _)
      · rw [Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
    · exact Fin.val_sub_one_of_ne_zero fun e => h (by rw [e]; rfl)
  rw [this]

theorem rot_low {n t : ℕ} (ht : t < 2^(n-1)) (u : ℕ) (hu : u < 2) :
    rot n (t+2^(n-1)*u) = u+2*t := by
  rw [rot, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ht, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem Q_rot {n w : ℕ} (M : Mat) (φ : ℕ → ℝ) (h : w+1 ≤ n) :
    Q n 1 w M φ = Q n 0 w M (fun t => φ (rot n t)) := by
  rw [Q, Q, pow_zero, sum_range_one, pow_one, show n-0-w = (n-1-w)+1 by omega, pow_succ, split_high]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => sum_congr rfl fun x hx =>
      sum_congr rfl fun y hy => ?_
  have e : ∀ z < 2^w, rot n (0+1*(z+2^w*(v+2^(n-1-w)*u))) = u+2*(z+2^w*v) := fun z hz => by
    have p : 2^(n-1) = 2^w*2^(n-1-w) := by rw [← pow_add]; congr 1; omega
    have l : z+2^w*v < 2^(n-1) := by
      rw [p]
      calc z+2^w*v < 2^w+2^w*v := by omega
        _ = 2^w*(v+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (mem_range.1 hv)
    rw [show 0+1*(z+2^w*(v+2^(n-1-w)*u)) = (z+2^w*v)+2^(n-1)*u by rw [p]; ring,
        rot_low l u (mem_range.1 hu)]
  rw [e x (mem_range.1 hx), e y (mem_range.1 hy)]

theorem Q_congr_fun {n lo w : ℕ} {M : Mat} {φ ψ : ℕ → ℝ} (h : lo+w ≤ n) (e : ∀ t < 2^n, φ t = ψ t) :
    Q n lo w M φ = Q n lo w M ψ := by
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => sum_congr rfl fun x hx =>
      sum_congr rfl fun y hy => ?_
  have l : ∀ z < 2^w, u+2^lo*(z+2^w*v) < 2^n := fun z hz => by
    have p : 2^n = 2^lo*(2^w*2^(n-lo-w)) := by rw [← pow_add, ← pow_add]; congr 1; omega
    rw [p]
    have h1 : z+2^w*v < 2^w*2^(n-lo-w) := by
      calc z+2^w*v < 2^w+2^w*v := by omega
        _ = 2^w*(v+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (mem_range.1 hv)
    calc u+2^lo*(z+2^w*v) < 2^lo+2^lo*(z+2^w*v) := by have := mem_range.1 hu; omega
      _ = 2^lo*((z+2^w*v)+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  rw [e _ (l x (mem_range.1 hx)), e _ (l y (mem_range.1 hy))]

/-- The form of a window matrix, summed over all places on the ring. -/
def RQ (w : ℕ) (M : Mat) (f : Bits N → ℝ) : ℝ := ∑ j : Fin N, Q N 0 w M (fr f j)

variable {f : Bits N → ℝ} {w : ℕ} {M M' : Mat}

theorem RQ_rgt (h : w+1 ≤ N) : RQ (w+1) (rgt w M) f = RQ w M f :=
  sum_congr rfl fun j _ => Q_rgt (by omega)

theorem RQ_lft (h : w+1 ≤ N) : RQ (w+1) (lft M) f = RQ w M f := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : Fin N)) fun j => Q N 0 w M (fr f j))
  refine sum_congr rfl fun j _ => ?_
  rw [Q_lft (by omega), zero_add, Q_rot _ _ h]
  exact Q_congr_fun (by omega) fun t ht => (fr_succ f j ht).symm

theorem RQ_nonneg (h : Psd w M) : 0 ≤ RQ w M f := sum_nonneg fun j _ => Q_nonneg h
theorem RQ_add : RQ w (fun x y => M x y + M' x y) f = RQ w M f + RQ w M' f := by
  rw [RQ, RQ, RQ, ← sum_add_distrib]; exact sum_congr rfl fun j _ => Q_add
theorem RQ_sub : RQ w (fun x y => M x y - M' x y) f = RQ w M f - RQ w M' f := by
  rw [RQ, RQ, RQ, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => Q_sub
theorem RQ_zero : RQ w (fun _ _ => 0) f = 0 := sum_eq_zero fun j _ => Q_zero

/-- **A certificate on a ring.** The matrices `S`, `P k`, `R k` appear at two neighboring places
with opposite signs. -/
theorem ring_cert {nb K : ℕ} (hN : nb+K+1 ≤ N) {S H : Mat} {P R Z : ℕ → Mat}
    (P0 : P K = fun _ _ => 0) (R0 : R K = fun _ _ => 0)
    (bot : Psd (nb+1) fun x y => H x y + lft S x y - rgt nb S x y - P 0 x y - R 0 x y)
    (lev : ∀ k < K, Psd (nb+k+2) fun x y => Z (k+1) x y + rgt (nb+k+1) (P k) x y + lft (R k) x y
    - P (k+1) x y - R (k+1) x y)
    (f : Bits N → ℝ) : 0 ≤ RQ (nb+1) H f + ∑ k ∈ range K, RQ (nb+k+2) (Z (k+1)) f := by
  have b := RQ_nonneg (f := f) bot
  simp only [RQ_sub, RQ_add] at b
  rw [RQ_lft (by omega), RQ_rgt (by omega)] at b
  have t : ∀ j ≤ K, 0 ≤ RQ (nb+1) H f + ∑ k ∈ range j, RQ (nb+k+2) (Z (k+1)) f - RQ (nb+j+1) (P j) f
      - RQ (nb+j+1) (R j) f := by
    intro j
    induction j with
    | zero => intro _; simp only [range_zero, sum_empty, add_zero]; linarith
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have l := RQ_nonneg (f := f) (lev j (by omega))
      simp only [RQ_sub, RQ_add] at l
      rw [show nb+j+2 = (nb+j+1)+1 by ring, RQ_lft (by omega), RQ_rgt (by omega)] at l
      rw [sum_range_succ, show nb+j+2 = nb+j+1+1 by ring, show nb+(j+1)+1 = nb+j+1+1 by ring]
      linarith
  have := t K le_rfl
  rw [P0, R0, RQ_zero, sub_zero, sub_zero] at this
  exact this

end
end Theory.KitaevGap.Ring
