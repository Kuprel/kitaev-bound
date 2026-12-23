import Kitaev.Gap.Mix
import Kitaev.Cut.Frame

/-! Compressed matrices on words of spins. Every vector of the family has a definite first and last
spin. All matrices
keep the first and the last spin of their window, so every inequality splits into the four cases of
these two spins. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
noncomputable section

/-- Bookkeeping for `2d` vectors, `d` with each first spin and `d` with each last spin. `rf`, `rl`
count inside these classes. -/
structure Lab (d : ℕ) where
  (fs ls rf rl : ℕ → ℕ)
  (pf pl : ℕ → ℕ → ℕ)
  hf : ∀ i < 2*d, fs i < 2 ∧ rf i < d ∧ pf (fs i) (rf i) = i
  hl : ∀ i < 2*d, ls i < 2 ∧ rl i < d ∧ pl (ls i) (rl i) = i
  hpf : ∀ s < 2, ∀ p < d, pf s p < 2*d ∧ fs (pf s p) = s ∧ rf (pf s p) = p
  hpl : ∀ t < 2, ∀ p < d, pl t p < 2*d ∧ ls (pl t p) = t ∧ rl (pl t p) = p

namespace Lab
variable {d : ℕ} (I : Lab d)
theorem sum_fs {s : ℕ} (hs : s < 2) (f : ℕ → ℝ) :
    ∑ i ∈ range (2*d), (if I.fs i = s then f i else 0) = ∑ p ∈ range d, f (I.pf s p) := by
  rw [← sum_filter]
  refine sum_nbij' I.rf (I.pf s) (fun i hi => ?_) (fun p hp => ?_) (fun i hi => ?_) (fun p hp => ?_)
      fun i hi => ?_
  · exact mem_range.2 (I.hf i (mem_range.1 (mem_filter.1 hi).1)).2.1
  · have := I.hpf s hs p (mem_range.1 hp); exact mem_filter.2 ⟨mem_range.2 this.1, this.2.1⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hi; have := (I.hf i (mem_range.1 h1)).2.2; rwa [h2] at this
  · exact (I.hpf s hs p (mem_range.1 hp)).2.2
  · obtain ⟨h1, h2⟩ := mem_filter.1 hi
    have := (I.hf i (mem_range.1 h1)).2.2; rw [h2] at this; rw [this]
theorem sum_ls {t : ℕ} (ht : t < 2) (f : ℕ → ℝ) :
    ∑ i ∈ range (2*d), (if I.ls i = t then f i else 0) = ∑ p ∈ range d, f (I.pl t p) := by
  rw [← sum_filter]
  refine sum_nbij' I.rl (I.pl t) (fun i hi => ?_) (fun p hp => ?_) (fun i hi => ?_) (fun p hp => ?_)
      fun i hi => ?_
  · exact mem_range.2 (I.hl i (mem_range.1 (mem_filter.1 hi).1)).2.1
  · have := I.hpl t ht p (mem_range.1 hp); exact mem_filter.2 ⟨mem_range.2 this.1, this.2.1⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hi; have := (I.hl i (mem_range.1 h1)).2.2; rwa [h2] at this
  · exact (I.hpl t ht p (mem_range.1 hp)).2.2
  · obtain ⟨h1, h2⟩ := mem_filter.1 hi
    have := (I.hl i (mem_range.1 h1)).2.2; rw [h2] at this; rw [this]
end Lab

/-- **Positivity class by class.** -/
theorem Psd_cls {w N m : ℕ} {M : Mat} (c : ℕ → ℕ) (hc : ∀ x < 2^w, c x < N) (T : ℕ → Mat)
    (u : ℕ → ℕ → ℝ)
    (h : ∀ x < 2^w, ∀ y < 2^w, M x y = if c x = c y then ∑ p ∈ range m, ∑ q ∈ range m,
    T (c x) p q * (u p x * u q y) else 0)
    (pT : ∀ k < N, Pos m (T k)) : Psd w M := fun f => by
  have e : ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), M x y * (f x * f y) =
      ∑ k ∈ range N, ∑ p ∈ range m, ∑ q ∈ range m, T k p q *
        ((∑ x ∈ range (2^w), if c x = k then u p x * f x else 0) * ∑ y ∈ range (2^w), if c y
            = k then u q y * f y else 0) := by
    have r : ∀ k p q, T k p q * ((∑ x ∈ range (2^w), if c x = k then u p x * f x else 0) * ∑ y ∈
        range (2^w), if c y = k then u q y * f y else 0) =
        ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), if c x = k then
            (if c y = k then T k p q * (u p x * u q y) * (f x * f y) else 0) else 0 := by
      intro k p q
      rw [sum_mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by split_ifs <;> ring
    simp only [r]
    have s1 : ∀ k, ∑ p ∈ range m, ∑ q ∈ range m, ∑ x ∈ range (2^w), ∑ y ∈ range (2^w),
        (if c x = k then (if c y = k then T k p q * (u p x * u q y) * (f x * f y) else 0) else 0) =
        ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), if c x = k then
            (if c y = k then (∑ p ∈ range m, ∑ q ∈ range m, T k p q * (u p x * u q y)) * (f x * f y)
            else 0) else 0 := by
      intro k
      calc _ = ∑ p ∈ range m, ∑ x ∈ range (2^w), ∑ q ∈ range m, ∑ y ∈ range (2^w),
            (if c x = k then (if c y = k then T k p q * (u p x * u q y) * (f x * f y) else 0) else
                0) := sum_congr rfl fun p _ => sum_comm
        _ = ∑ x ∈ range (2^w), ∑ p ∈ range m, ∑ q ∈ range m, ∑ y ∈ range (2^w),
            (if c x = k then (if c y = k then T k p q * (u p x * u q y) * (f x * f y) else 0) else
                0) := sum_comm
        _ = ∑ x ∈ range (2^w), ∑ p ∈ range m, ∑ y ∈ range (2^w), ∑ q ∈ range m,
            (if c x = k then (if c y = k then T k p q * (u p x * u q y) * (f x * f y) else 0) else
                0) := sum_congr rfl fun x _ => sum_congr rfl fun p _ => sum_comm
        _ = ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), ∑ p ∈ range m, ∑ q ∈ range m,
            (if c x = k then (if c y = k then T k p q * (u p x * u q y) * (f x * f y) else 0) else
                0) := sum_congr rfl fun x _ => sum_comm
        _ = _ := sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
            split_ifs
            · rw [sum_mul]; exact sum_congr rfl fun p _ => by rw [sum_mul]
            · simp
            · simp
    rw [sum_congr rfl fun k _ => s1 k]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    rw [h x (mem_range.1 hx) y (mem_range.1 hy), sum_ite_eq,
        if_pos (mem_range.2 (hc x (mem_range.1 hx)))]
    by_cases q : c x = c y
    · rw [if_pos q.symm, if_pos q]
    · rw [if_neg fun h => q h.symm, if_neg q, zero_mul]
  rw [e]
  exact sum_nonneg fun k hk => pT k (mem_range.1 hk) _

/-- A family whose vectors have a definite first and last spin. -/
structure LFam (d nb : ℕ) (I : Lab d) extends Fam (2*d) nb where
  nb1 : 1 ≤ nb
  van : ∀ k, ∀ i < 2*d, ∀ w < 2^(nb+k), V k i w ≠ 0 → w%2 = I.fs i ∧ w/2^(nb+k-1) = I.ls i

namespace LFam
variable {d nb : ℕ} {I : Lab d} (F : LFam d nb I)

/-- Blocks by first and last spin. -/
abbrev Blk := ℕ → ℕ → Mat

/-- First spin free. -/
def P (A : Blk) (k : ℕ) : Mat :=
  fun x y => if x%2 = y%2 ∧ x/2^(nb+k) = y/2^(nb+k) then ∑ p ∈ range d, ∑ q ∈ range d,
  A (x%2) (x/2^(nb+k)) p q * (F.V k (I.pl (x/2^(nb+k)) p) (x/2) * F.V k (I.pl (x/2^(nb+k)) q) (y/2))
      else 0
/-- Last spin free. -/
def Q (A : Blk) (k : ℕ) : Mat :=
  fun x y => if x%2 = y%2 ∧ x/2^(nb+k) = y/2^(nb+k) then ∑ p ∈ range d, ∑ q ∈ range d,
  A (x%2) (x/2^(nb+k)) p q * (F.V k (I.pf (x%2) p) (x%2^(nb+k)) * F.V k (I.pf (x%2) q) (y%2^(nb+k)))
      else 0
/-- Both end spins free. -/
def Z (A : Blk) (k : ℕ) : Mat :=
  fun x y => if x%2 = y%2 ∧ x/2^(nb+k+1) = y/2^(nb+k+1) then ∑ i ∈ range (2*d), ∑ j ∈ range (2*d),
  A (x%2) (x/2^(nb+k+1)) i j * (F.V k i (x/2%2^(nb+k)) * F.V k j (y/2%2^(nb+k))) else 0
/-- Closings, one block for each first spin. -/
def Cf (A : ℕ → Mat) (k : ℕ) : Mat := fun x y => if x%2 = y%2 then ∑ p ∈ range d, ∑ q ∈ range d,
  A (x%2) p q * (F.V k (I.pf (x%2) p) x * F.V k (I.pf (x%2) q) y) else 0
/-- The closing with last spin down. -/
def C1 (A : Mat) (k : ℕ) :
    Mat := fun x y => ∑ p ∈ range d, ∑ q ∈ range d, A p q
    * (F.V k (I.pl 1 p) x * F.V k (I.pl 1 q) y)

/-- The parts of a level, for first spin `s` and last spin `t`. -/
def oP (I : Lab d) (A : Blk) (s : ℕ) :
    Mat := fun i j => if I.ls i = I.ls j then A s (I.ls i) (I.rl i) (I.rl j) else 0
def oQ (I : Lab d) (A : Blk) (t : ℕ) :
    Mat := fun i j => if I.fs i = I.fs j then A (I.fs i) t (I.rf i) (I.rf j) else 0
def cP (A : Blk) (s t : ℕ) :
    Mat := fun i j => ∑ p ∈ range d, ∑ q ∈ range d, A s t p q
    * (F.R (I.pl t p) t i * F.R (I.pl t q) t j)
def cQ (A : Blk) (s t : ℕ) :
    Mat := fun i j => ∑ p ∈ range d, ∑ q ∈ range d, A s t p q
    * (F.L (I.pf s p) s i * F.L (I.pf s q) s j)

variable {k x y : ℕ}

theorem two_div {w x : ℕ} (hx : x < 2^(w+1)) : x/2^w < 2 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hx

/-- The last spin of the middle. -/
theorem last_mid {w : ℕ} (hw : 1 ≤ w) (x : ℕ) : x%2^(w+1)/2^w = x/2%2^w/2^(w-1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hw
  rw [Nat.add_sub_cancel, show 2^(m+1+1) = 2^(m+1)*2 by rw [pow_succ], Nat.mod_mul_right_div_self,
      show 2^(m+1) = 2^m*2 by rw [pow_succ], Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul, mul_comm 2 (2^m)]
/-- The first spin of the middle. -/
theorem first_mid {w : ℕ} (hw : 1 ≤ w) (x : ℕ) : x/2%2^w%2 = x/2%2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hw
  exact Nat.mod_mod_of_dvd _ ⟨2^m, by rw [pow_succ]; ring⟩

include F in
theorem rgt_P (A : Blk) (hx : x < 2^(nb+k+2)) (hy : y < 2^(nb+k+2)) :
    rgt (nb+k+1) (F.P A k) x y = F.Z (fun s _ => oP I A s) k x y := by
  have nb1 := F.nb1
  have mm : ∀ z, z%2^(nb+k+1)%2 = z%2 :=
    fun z => Nat.mod_mod_of_dvd _ ⟨2^(nb+k), by rw [pow_succ]; ring⟩
  have md : ∀ z, z%2^(nb+k+1)/2 = z/2%2^(nb+k) := fun z => by
    rw [pow_succ', Nat.mod_mul_right_div_self]
  have lm : ∀ z, z%2^(nb+k+1)/2^(nb+k) = z/2%2^(nb+k)/2^(nb+k-1) := last_mid (by omega)
  rw [rgt, Z]
  by_cases h1 : x/2^(nb+k+1) = y/2^(nb+k+1)
  · rw [if_pos h1, P, mm, mm, md, md, lm, lm]
    by_cases h2 : x%2 = y%2
    · rw [if_pos (show x%2 = y%2 ∧ x/2^(nb+k+1) = y/2^(nb+k+1) from ⟨h2, h1⟩)]
      set a := x/2%2^(nb+k) with ha
      set b := y/2%2^(nb+k) with hb
      have la : a < 2^(nb+k) := Nat.mod_lt _ (by positivity)
      have lb : b < 2^(nb+k) := Nat.mod_lt _ (by positivity)
      have la' : a/2^(nb+k-1) < 2 := two_div (by rwa [Nat.sub_add_cancel (by omega)])
      -- only vectors with the last spin of the word
      have va : ∀ i ∈ range (2*d), ∀ c : ℝ, c * F.V k i a = if I.ls i
          = a/2^(nb+k-1) then c * F.V k i a else 0 := fun i hi c => by
        split_ifs with h
        · rfl
        · by_cases z : F.V k i a = 0
          · rw [z, mul_zero]
          · exact absurd (F.van k i (mem_range.1 hi) a la z).2.symm h
      have vb : ∀ i ∈ range (2*d), ∀ c : ℝ, c * F.V k i b = if I.ls i
          = b/2^(nb+k-1) then c * F.V k i b else 0 := fun i hi c => by
        split_ifs with h
        · rfl
        · by_cases z : F.V k i b = 0
          · rw [z, mul_zero]
          · exact absurd (F.van k i (mem_range.1 hi) b lb z).2.symm h
      have lb' : b/2^(nb+k-1) < 2 := two_div (by rwa [Nat.sub_add_cancel (by omega)])
      have e : ∑ i ∈ range (2*d), ∑ j ∈ range (2*d), oP I A (x%2) i j * (F.V k i a * F.V k j b) =
          ∑ p ∈ range d, ∑ q ∈ range d, oP I A (x%2) (I.pl (a/2^(nb+k-1)) p) (I.pl (b/2^(nb+k-1)) q)
              * (F.V k (I.pl (a/2^(nb+k-1)) p) a * F.V k (I.pl (b/2^(nb+k-1)) q) b) := by
        rw [← I.sum_ls la' (fun i => ∑ q ∈ range d, oP I A (x%2) i (I.pl (b/2^(nb+k-1)) q)
            * (F.V k i a * F.V k (I.pl (b/2^(nb+k-1)) q) b))]
        refine sum_congr rfl fun i hi => ?_
        rw [← I.sum_ls lb' (fun j => oP I A (x%2) i j * (F.V k i a * F.V k j b))]
        by_cases h : I.ls i = a/2^(nb+k-1)
        · rw [if_pos h]
          exact sum_congr rfl fun j hj => by rw [← mul_assoc, vb j hj]; split_ifs <;> rfl
        · rw [if_neg h]
          refine sum_eq_zero fun j _ => ?_
          rw [show oP I A (x%2) i j * (F.V k i a * F.V k j b)
              = oP I A (x%2) i j * F.V k j b * F.V k i a by ring, va i hi, if_neg h]
      rw [e]
      by_cases h3 : a/2^(nb+k-1) = b/2^(nb+k-1)
      · rw [if_pos ⟨h2, h3⟩, ← h3]
        refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
        obtain ⟨-, p1, p2⟩ := I.hpl _ la' p (mem_range.1 hp)
        obtain ⟨-, q1, q2⟩ := I.hpl _ la' q (mem_range.1 hq)
        rw [oP, p1, q1, p2, q2, if_pos rfl]
      · rw [if_neg fun h => h3 h.2]
        symm
        refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
        rw [oP, (I.hpl _ la' p (mem_range.1 hp)).2.1, (I.hpl _ lb' q (mem_range.1 hq)).2.1,
            if_neg h3, zero_mul]
    · rw [if_neg fun h => h2 h.1, if_neg fun h => h2 h.1]
  · rw [if_neg h1, if_neg fun h => h1 h.2]

include F in
theorem lft_Q (A : Blk) (hx : x < 2^(nb+k+2)) (hy : y < 2^(nb+k+2)) :
    lft (F.Q A k) x y = F.Z (fun _ t => oQ I A t) k x y := by
  have nb1 := F.nb1
  have dd : ∀ z, z/2/2^(nb+k) = z/2^(nb+k+1) := fun z => by rw [Nat.div_div_eq_div_mul, pow_succ']
  have fm : ∀ z, z/2%2^(nb+k)%2 = z/2%2 := first_mid (by omega)
  rw [lft, Z]
  by_cases h2 : x%2 = y%2
  · rw [if_pos h2, Q, dd, dd]
    by_cases h1 : x/2^(nb+k+1) = y/2^(nb+k+1)
    · rw [if_pos (show x%2 = y%2 ∧ x/2^(nb+k+1) = y/2^(nb+k+1) from ⟨h2, h1⟩), ← fm x, ← fm y]
      set a := x/2%2^(nb+k) with ha
      set b := y/2%2^(nb+k) with hb
      have la : a < 2^(nb+k) := Nat.mod_lt _ (by positivity)
      have lb : b < 2^(nb+k) := Nat.mod_lt _ (by positivity)
      have la' : a%2 < 2 := Nat.mod_lt _ (by norm_num)
      have lb' : b%2 < 2 := Nat.mod_lt _ (by norm_num)
      have va : ∀ i ∈ range (2*d), ∀ c : ℝ, c * F.V k i a = if I.fs i
          = a%2 then c * F.V k i a else 0 := fun i hi c => by
        split_ifs with h
        · rfl
        · by_cases z : F.V k i a = 0
          · rw [z, mul_zero]
          · exact absurd (F.van k i (mem_range.1 hi) a la z).1.symm h
      have vb : ∀ i ∈ range (2*d), ∀ c : ℝ, c * F.V k i b = if I.fs i
          = b%2 then c * F.V k i b else 0 := fun i hi c => by
        split_ifs with h
        · rfl
        · by_cases z : F.V k i b = 0
          · rw [z, mul_zero]
          · exact absurd (F.van k i (mem_range.1 hi) b lb z).1.symm h
      set t := x/2^(nb+k+1)
      have e : ∑ i ∈ range (2*d), ∑ j ∈ range (2*d), oQ I A t i j * (F.V k i a * F.V k j b) =
          ∑ p ∈ range d, ∑ q ∈ range d, oQ I A t (I.pf (a%2) p) (I.pf (b%2) q)
              * (F.V k (I.pf (a%2) p) a * F.V k (I.pf (b%2) q) b) := by
        rw [← I.sum_fs la' (fun i => ∑ q ∈ range d, oQ I A t i (I.pf (b%2) q)
            * (F.V k i a * F.V k (I.pf (b%2) q) b))]
        refine sum_congr rfl fun i hi => ?_
        rw [← I.sum_fs lb' (fun j => oQ I A t i j * (F.V k i a * F.V k j b))]
        by_cases h : I.fs i = a%2
        · rw [if_pos h]
          exact sum_congr rfl fun j hj => by rw [← mul_assoc, vb j hj]; split_ifs <;> rfl
        · rw [if_neg h]
          refine sum_eq_zero fun j _ => ?_
          rw [show oQ I A t i j * (F.V k i a * F.V k j b)
              = oQ I A t i j * F.V k j b * F.V k i a by ring, va i hi, if_neg h]
      rw [e]
      by_cases h3 : a%2 = b%2
      · rw [if_pos ⟨h3, h1⟩, ← h3]
        refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
        obtain ⟨-, p1, p2⟩ := I.hpf _ la' p (mem_range.1 hp)
        obtain ⟨-, q1, q2⟩ := I.hpf _ la' q (mem_range.1 hq)
        rw [oQ, p1, q1, p2, q2, if_pos rfl]
      · rw [if_neg fun h => h3 h.1]
        symm
        refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
        rw [oQ, (I.hpf _ la' p (mem_range.1 hp)).2.1, (I.hpf _ lb' q (mem_range.1 hq)).2.1,
            if_neg h3, zero_mul]
    · rw [if_neg fun h => h1 h.2, if_neg fun h => h1 h.2]
  · rw [if_neg h2, if_neg fun h => h2 h.1]

/-- Two linear combinations multiplied and collected. -/
theorem col2 {m : ℕ} (A : Mat) (p q : ℕ → ℕ → ℝ) (v v' : ℕ → ℝ) :
    ∑ i ∈ range d, ∑ j ∈ range d, A i j * ((∑ o ∈ range m, p i o * v o) * ∑ o ∈ range m,
    q j o * v' o) =
    ∑ o ∈ range m, ∑ o' ∈ range m, (∑ i ∈ range d, ∑ j ∈ range d, A i j * (p i o * q j o'))
    * (v o * v' o') := by
  have e : ∀ i j, A i j * ((∑ o ∈ range m, p i o * v o) * ∑ o ∈ range m, q j o * v' o) =
      ∑ o ∈ range m, ∑ o' ∈ range m, A i j * (p i o * q j o') * (v o * v' o') := by
    intro i j
    rw [sum_mul_sum, mul_sum]; refine sum_congr rfl fun o _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun o' _ => by ring
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j]
  simp only [sum_mul]
  calc _ = ∑ i ∈ range d, ∑ o ∈ range m, ∑ j ∈ range d, ∑ o' ∈ range m,
      A i j * (p i o * q j o') * (v o * v' o') :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ o ∈ range m, ∑ i ∈ range d, ∑ j ∈ range d, ∑ o' ∈ range m,
        A i j * (p i o * q j o') * (v o * v' o') := sum_comm
    _ = ∑ o ∈ range m, ∑ i ∈ range d, ∑ o' ∈ range m, ∑ j ∈ range d,
        A i j * (p i o * q j o') * (v o * v' o') :=
        sum_congr rfl fun o _ => sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_congr rfl fun o _ => sum_comm

include F in
/-- One more spin on the right. -/
theorem V_r {i t : ℕ} (hi : i < 2*d) {x : ℕ} (hx : x < 2^(nb+k+1)) (ht : x/2^(nb+k) = t) :
    F.V (k+1) i x = ∑ o ∈ range (2*d), F.R i t o * F.V k o (x%2^(nb+k)) := by
  subst ht
  conv_lhs => rw [(Nat.mod_add_div x (2^(nb+k))).symm]
  exact F.hR k i hi _ (Nat.mod_lt _ (by positivity)) _ (two_div hx)
include F in
/-- One more spin on the left. -/
theorem V_l {i s : ℕ} (hi : i < 2*d) {x : ℕ} (hx : x < 2^(nb+k+1)) (hs : x%2 = s) :
    F.V (k+1) i x = ∑ o ∈ range (2*d), F.L i s o * F.V k o (x/2) := by
  subst hs
  conv_lhs => rw [(Nat.mod_add_div x 2).symm]
  exact F.hL k i hi _ (by rw [pow_succ] at hx; omega) _ (Nat.mod_lt _ (by norm_num))

include F in
theorem P_succ (A : Blk) (hx : x < 2^(nb+k+2)) (hy : y < 2^(nb+k+2)) :
    F.P A (k+1) x y = F.Z (fun s t => F.cP A s t) k x y := by
  have h2 : ∀ z, z < 2^(nb+k+2) → z/2 < 2^(nb+k+1) := fun z hz => by
    rw [show nb+k+2 = nb+k+1+1 by ring, pow_succ] at hz; omega
  have dd : ∀ z, z/2/2^(nb+k) = z/2^(nb+k+1) := fun z => by rw [Nat.div_div_eq_div_mul, pow_succ']
  rw [P, Z, ← add_assoc]
  by_cases h : x%2 = y%2 ∧ x/2^(nb+k+1) = y/2^(nb+k+1)
  · rw [if_pos h, if_pos h]
    have t2 : x/2^(nb+k+1) < 2 := two_div hx
    set t := x/2^(nb+k+1) with ht
    rw [sum_congr rfl fun p hp => sum_congr rfl fun q hq => by
      rw [F.V_r (I.hpl t t2 p (mem_range.1 hp)).1 (h2 x hx) (dd x),
          F.V_r (I.hpl t t2 q (mem_range.1 hq)).1 (h2 y hy) ((dd y).trans h.2.symm)]]
    exact col2 (A (x%2) t) (fun p o => F.R (I.pl t p) t o) (fun q o => F.R (I.pl t q) t o) _ _
  · rw [if_neg h, if_neg h]

include F in
theorem Q_succ (A : Blk) (hx : x < 2^(nb+k+2)) (hy : y < 2^(nb+k+2)) :
    F.Q A (k+1) x y = F.Z (fun s t => F.cQ A s t) k x y := by
  have mm : ∀ z, z%2^(nb+k+1)%2 = z%2 :=
    fun z => Nat.mod_mod_of_dvd _ ⟨2^(nb+k), by rw [pow_succ]; ring⟩
  have md : ∀ z, z%2^(nb+k+1)/2 = z/2%2^(nb+k) := fun z => by
    rw [pow_succ', Nat.mod_mul_right_div_self]
  have ml : ∀ z, z%2^(nb+k+1) < 2^(nb+k+1) := fun z => Nat.mod_lt _ (by positivity)
  rw [Q, Z, ← add_assoc]
  by_cases h : x%2 = y%2 ∧ x/2^(nb+k+1) = y/2^(nb+k+1)
  · rw [if_pos h, if_pos h]
    have s2 : x%2 < 2 := Nat.mod_lt _ (by norm_num)
    set s := x%2 with hs
    rw [sum_congr rfl fun p hp => sum_congr rfl fun q hq => by
      rw [F.V_l (I.hpf s s2 p (mem_range.1 hp)).1 (ml x) (mm x),
          F.V_l (I.hpf s s2 q (mem_range.1 hq)).1 (ml y) ((mm y).trans h.1.symm), md, md]]
    exact col2 (A s (x/2^(nb+k+1))) (fun p o => F.L (I.pf s p) s o) (fun q o => F.L (I.pf s q) s o)
        _ _
  · rw [if_neg h, if_neg h]

include F in
/-- **A level from its four small matrices.** -/
theorem level_psd {T : Blk} (h : ∀ s < 2, ∀ t < 2, Pos (2*d) (T s t)) : Psd (nb+k+2) (F.Z T k) := by
  refine Psd_cls (N := 4) (fun x => x%2 + 2*(x/2^(nb+k+1))) (fun x hx => ?_)
      (fun c => T (c%2) (c/2)) (fun i x => F.V k i (x/2%2^(nb+k))) (fun x hx y hy => ?_)
    (fun c hc => h _ (Nat.mod_lt _ (by norm_num)) _ (by omega))
  · have := two_div hx; omega
  · have e : ∀ z, (z%2 + 2*(z/2^(nb+k+1)))%2 = z%2 ∧ (z%2 + 2*(z/2^(nb+k+1)))/2 = z/2^(nb+k+1) :=
      fun z => by omega
    rw [Z]
    rw [(e x).1, (e x).2]
    exact if_congr (by omega) rfl rfl

/-- The matrix of a level: `u A + v B` on the left part, `C` on the right part, minus `c` times the
next level. -/
def lvl (u v c : ℝ) (Y A B C A' C' : Blk) (s t : ℕ) : Mat := fun i j =>
  Y s t i j + u * oP I A s i j + v * oP I B s i j + oQ I C t i j - c * F.cP A' s t i j
      - c * F.cQ C' s t i j

include F in
theorem lvl_psd {u v c : ℝ} {Y A B C A' C' : Blk} (h : ∀ s < 2, ∀ t < 2,
    Pos (2*d) (F.lvl u v c Y A B C A' C' s t)) :
    Psd (nb+k+2) fun x y => F.Z Y k x y + u * rgt (nb+k+1) (F.P A k) x y
    + v * rgt (nb+k+1) (F.P B k) x y + lft (F.Q C k) x y -
      c * F.P A' (k+1) x y - c * F.Q C' (k+1) x y := by
  refine Psd_congr (fun x hx y hy => ?_) (F.level_psd (k := k) h)
  rw [F.rgt_P A hx hy, F.rgt_P B hx hy, F.lft_Q C hx hy, F.P_succ A' hx hy, F.Q_succ C' hx hy]
  simp only [Z]
  split_ifs
  · simp only [lvl, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · ring

end LFam
end
end Theory.KitaevGap.Window
