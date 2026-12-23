import Kitaev.Cut.Block

/-! One kernel test for all matrix inequalities. A matrix is a list of terms: `Jᵀ A J`, a small matrix put on
selected places, or one entry per row. The whole matrix is written as one integer, `w` bits per entry, and
eliminated row by row in exact integers; what is left must be small.
An entry of `s+1` bits in a stored row stands for its value minus `2^s`. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Cert
open Finset Block

/-- Row `i` of a matrix stored as one number, `W` bits per row. -/
def row (W x i : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul W i)) (Nat.pow 2 W)
/-- Digit `i` of a stored row: `w` bits per place. -/
def di (w s x i : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul w i)) (Nat.pow 2 (Nat.succ s))
/-- Entry `i` of a stored row. -/
def en (w s x i : ℕ) : ℤ := Int.subNatNat (di w s x i) (Nat.pow 2 s)
/-- The stored row as a number with signed digits. -/
def rw' (w s m x : ℕ) : ℤ := Int.subNatNat x (geo w (Nat.pow 2 s) m)
/-- Nothing outside the places that are read. -/
def fit (w s m x : ℕ) : Bool := Nat.beq (Nat.land x (geo w (Nat.sub (Nat.pow 2 (Nat.succ s)) 1) m)) x

theorem di_eq (w s x i : ℕ) : di w s x i = x / 2^(w*i) % 2^(s+1) := by
  show (x >>> (w*i)) % 2^(s+1) = _
  rw [Nat.shiftRight_eq_div_pow]
theorem di_lt (w s x i : ℕ) : di w s x i < 2^(s+1) := by rw [di_eq]; exact Nat.mod_lt _ (by positivity)
theorem en_eq (w s x i : ℕ) : en w s x i = (di w s x i : ℤ) - 2^s := by
  have : en w s x i = Int.subNatNat (di w s x i) (2^s) := rfl
  rw [this, Int.subNatNat_eq_coe]; push_cast; rfl

theorem en_le (w s x i : ℕ) : |en w s x i| ≤ 2^s := by
  rw [en_eq]
  have h : ((di w s x i : ℕ):ℤ) < 2^s*2 := by rw [← pow_succ]; exact_mod_cast di_lt w s x i
  have g : (0:ℤ) ≤ ((di w s x i : ℕ):ℤ) := Int.natCast_nonneg _
  rw [abs_le]; constructor <;> linarith

theorem fit_digits {w s m x : ℕ} (hs : s < w) (h : fit w s m x = true) : x = ∑ j ∈ range m, di w s x j * 2^(w*j) := by
  have h : x &&& geo w (2^(s+1)-1) m = x := Nat.eq_of_beq_eq_true h
  have p2 : 2^(s+1) ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hs
  have pp : 0 < 2^(s+1) := by positivity
  have hz : ∀ j < m, (fun _ => 2^(s+1)-1) j < 2^w := fun _ _ => by show 2^(s+1)-1 < 2^w; omega
  rw [geo_eq (by omega)] at h
  have xl : x < 2^(w*m) := by rw [← h]; exact Nat.and_le_right.trans_lt (sum_digits hz)
  conv_lhs => rw [← digits w x m xl]
  refine sum_congr rfl fun j hj => ?_
  have k := congrArg (fun y => y / 2^(w*j) % 2^w) h
  simp only [Nat.and_div_two_pow, Nat.and_mod_two_pow] at k
  rw [digit_sum hz (mem_range.1 hj), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hs)] at k
  rw [di_eq, k]

theorem fit_rep {w s m x : ℕ} (hs : s < w) (h : fit w s m x = true) : Rep w m (rw' w s m x) (en w s x) (2^s) := by
  refine ⟨?_, fun j _ => en_le _ _ _ _⟩
  have e : rw' w s m x = (x:ℤ) - ((geo w (2^s) m : ℕ):ℤ) := Int.subNatNat_eq_coe
  rw [e, geo_eq (by omega)]
  conv_lhs => rw [fit_digits hs h]
  simp only [en_eq, sub_mul, sum_sub_distrib]
  push_cast; rfl

/-! ### Rows and columns of a square -/

/-- The matrix `T` as one number, `w` bits per entry. -/
def mat (w m : ℕ) (T : ℕ → ℕ → ℤ) : ℤ := ∑ i ∈ range m, (∑ j ∈ range m, T i j * 2^(w*j)) * 2^(w*m*i)

theorem mat_rep {w m : ℕ} {T : ℕ → ℕ → ℤ} {β : ℤ} (h : ∀ i < m, ∀ j < m, |T i j| ≤ β) :
    Rep w (m*m) (mat w m T) (fun n => T (n/m) (n%m)) β := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Block.Rep, mat]
  refine ⟨?_, fun n hn => h _ (Nat.div_lt_of_lt_mul hn) _ (Nat.mod_lt _ hm)⟩
  rw [sum_square, mat]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  show _ = T ((m*i+j)/m) ((m*i+j)%m) * _
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, mul_assoc, ← pow_add]
  congr 2; ring

theorem mat_outer (w m : ℕ) (a b : ℕ → ℤ) : (∑ i ∈ range m, a i * 2^(w*m*i)) * (∑ j ∈ range m, b j * 2^(w*j)) = mat w m fun i j => a i * b j := by
  rw [mat, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem mat_diag {w m : ℕ} (hw : 0 < w) (c : ℕ) : ((geo (Nat.mul w (Nat.succ m)) c m : ℕ) : ℤ) = mat w m fun i j => if j = i then c else 0 := by
  have : 0 < w*(m+1) := by positivity
  show ((geo (w*(m+1)) c m : ℕ) : ℤ) = _
  rw [geo_eq this, mat]; push_cast
  refine sum_congr rfl fun i hi => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq', hi, if_true]
  rw [mul_assoc (c:ℤ), ← pow_add]; congr 2; ring

/-- The `m` places of `x`, moved from distance `w` to distance `w m`. -/
def spr (w m s x : ℕ) : ℕ :=
  Nat.land (Nat.mul x (geo (Nat.mul w (Nat.sub m 1)) 1 m)) (geo (Nat.mul w m) (Nat.sub (Nat.pow 2 (Nat.succ s)) 1) m)

theorem spr_eq {w m s : ℕ} (hw : 0 < w) (hm : 2 ≤ m) {n : ℕ → ℕ} (hn : ∀ j < m, n j < 2^(s+1)) (hb : m*m*2^(s+1) ≤ 2^w) :
    spr w m s (∑ j ∈ range m, n j * 2^(w*j)) = ∑ i ∈ range m, n i * 2^(w*m*i) := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q+1 := ⟨m-1, by omega⟩
  have hq : 0 < q := by omega
  have w1 : 0 < w*q := by positivity
  have w2 : 0 < w*(q+1) := by positivity
  have p2 : 2^(s+1) ≤ 2^w := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hb
  have pp : 0 < 2^(s+1) := by positivity
  set z : ℕ → ℕ := fun k => ∑ i ∈ range (q+1), ∑ j ∈ range (q+1), if k = q*i+j then n j else 0 with hz
  set μ : ℕ → ℕ := fun k => if k%(q+1) = 0 then 2^(s+1)-1 else 0 with hμ
  have zl : ∀ k < (q+1)*(q+1), z k < 2^w := by
    intro k _
    refine lt_of_lt_of_le (sum_lt_sum_of_nonempty (g := fun _ => (q+1)*2^(s+1)) ⟨0, by simp⟩ fun i _ => ?_) ?_
    · refine lt_of_lt_of_le (sum_lt_sum_of_nonempty (g := fun _ => 2^(s+1)) ⟨0, by simp⟩ fun j hj => ?_) (by simp)
      split_ifs
      · exact hn j (mem_range.1 hj)
      · exact pp
    · rw [sum_const, card_range, smul_eq_mul, ← mul_assoc]; exact hb
  have μl : ∀ k < (q+1)*(q+1), μ k < 2^w := by
    intro k _; simp only [hμ]; split_ifs <;> omega
  have e1 : (∑ j ∈ range (q+1), n j * 2^(w*j)) * geo (w*q) 1 (q+1) = ∑ k ∈ range ((q+1)*(q+1)), z k * 2^(w*k) := by
    rw [geo_eq w1, mul_sum]
    simp only [hz, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq', if_pos (mem_range.2 (by nlinarith)), one_mul, mul_assoc, ← pow_add]
    congr 2; ring
  have e2 : geo (w*(q+1)) (2^(s+1)-1) (q+1) = ∑ k ∈ range ((q+1)*(q+1)), μ k * 2^(w*k) := by
    rw [geo_eq w2, sum_square]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single 0]
    · simp only [hμ]; rw [add_zero, Nat.mul_mod_right, if_pos rfl]; congr 2; ring
    · intro j hj hne
      simp only [hμ]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hj), if_neg hne, zero_mul]
    · intro h; simp at h
  show (_ * geo (w*q) 1 (q+1)) &&& geo (w*(q+1)) (2^(s+1)-1) (q+1) = _
  rw [e1, e2, land_sum zl μl, sum_square]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [sum_eq_single 0]
  · have zi : z ((q+1)*i) = n i := by
      simp only [hz]
      rw [sum_eq_single i, sum_eq_single i, if_pos (by ring)]
      · intro j hj hne; rw [if_neg]; intro h; apply hne; nlinarith
      · intro h; exact absurd (mem_range.2 hi) h
      · intro i' hi' hne
        refine sum_eq_zero fun j hj => if_neg fun h => hne ?_
        have hi' := mem_range.1 hi'
        have hj := mem_range.1 hj
        have a : ((q+1)*i' + j) % (q+1) = ((q+1)*i + i') % (q+1) := by congr 1; linarith
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi'] at a
        have b : (q+1)*i' = (q+1)*i := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega) b
      · intro h; exact absurd (mem_range.2 hi) h
    rw [add_zero, zi]
    simp only [hμ]
    rw [Nat.mul_mod_right, if_pos rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hn i hi)]
    congr 2; ring
  · intro j hj hne
    simp only [hμ]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hj), if_neg hne, Nat.and_zero, zero_mul]
  · intro h; simp at h

/-- A stored row as a column. -/
def col (w m s x : ℕ) : ℤ := Int.subNatNat (spr w m s x) (geo (Nat.mul w m) (Nat.pow 2 s) m)
theorem col_eq {w m s x : ℕ} (hs : s < w) (hm : 2 ≤ m) (hb : m*m*2^(s+1) ≤ 2^w) (h : fit w s m x = true) :
    col w m s x = ∑ i ∈ range m, en w s x i * 2^(w*m*i) := by
  have hw : 0 < w := by omega
  have e : col w m s x = ((spr w m s x : ℕ):ℤ) - ((geo (w*m) (2^s) m : ℕ):ℤ) := Int.subNatNat_eq_coe
  rw [e, geo_eq (by positivity)]
  conv_lhs => rw [fit_digits hs h, spr_eq hw hm (fun j _ => di_lt w s x j) hb]
  simp only [en_eq, sub_mul, sum_sub_distrib]
  push_cast; rfl

/-- Entries `u` bits apart put `v` bits apart. -/
noncomputable def spread (u v s x n : ℕ) : ℕ := sumN (fun q => Nat.shiftLeft (di u s x q) (Nat.mul v q)) n
theorem spread_eq (u v s x n : ℕ) : spread u v s x n = ∑ q ∈ range n, di u s x q * 2^(v*q) := by
  rw [spread, sumN_eq]
  exact sum_congr rfl fun q _ => Nat.shiftLeft_eq _ _

theorem spread_en {u v s x n : ℕ} (hv : 0 < v) :
    Int.subNatNat (spread u v s x n) (geo v (Nat.pow 2 s) n) = ∑ q ∈ range n, en u s x q * 2^(v*q) := by
  have e : Int.subNatNat (spread u v s x n) (geo v (2^s) n) = ((spread u v s x n : ℕ):ℤ) - ((geo v (2^s) n : ℕ):ℤ) := Int.subNatNat_eq_coe
  show Int.subNatNat (spread u v s x n) (geo v (2^s) n) = _
  rw [e, geo_eq hv, spread_eq]
  simp only [en_eq, sub_mul, sum_sub_distrib]
  push_cast; rfl

/-! ### Terms -/

inductive Tm where
  /-- `c Jᵀ A J`, `A` of size `D` with entries of `a+1` bits stored `u` bits apart, `J` with entries of `j+1` bits. -/
  | cj (c : ℤ) (D u a : ℕ) (A : Code) (j : ℕ) (J : Code)
  /-- `c α` times row `f α` of `A`, entry `q` at place `o α + s q`. -/
  | pl (c : ℕ → ℤ) (cb D u a : ℕ) (A : Code) (f : ℕ → ℕ) (s : ℕ) (o : ℕ → ℕ)
  /-- The same with entry `q` at place `pos q α`. -/
  | pg (c : ℕ → ℤ) (cb D u a : ℕ) (A : Code) (f : ℕ → ℕ) (pos : ℕ → ℕ → ℕ)
  /-- One entry per row, at place `σ α`. -/
  | dg (c : ℕ → ℤ) (cb : ℕ) (σ : ℕ → ℕ)

noncomputable def every (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun k ih => cond (p k) ih false) n
theorem every_eq {p : ℕ → Bool} {n : ℕ} (h : every p n = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h : cond (p n) (every p n) false = true := h
    intro i hi
    cases hp : p n with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · exact ih h i h1
      · rw [h1, hp]

def two (w p : ℕ) : ℤ := Int.ofNat (Nat.pow 2 (Nat.mul w p))
theorem two_eq (w p : ℕ) : two w p = 2^(w*p) := by show ((2^(w*p) : ℕ):ℤ) = _; push_cast; rfl
def absle (c : ℤ) (b : ℕ) : Bool := Nat.ble (Int.natAbs c) b
theorem absle_le {c : ℤ} {b : ℕ} (h : absle c b = true) : |c| ≤ (b:ℤ) := by
  have : c.natAbs ≤ b := Nat.le_of_ble_eq_true h
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

namespace Tm
/-- Row `α`. For `cj` the kernel never computes it. -/
noncomputable def row (w m : ℕ) (α : ℕ) : Tm → ℤ
  | cj c D u a A j J => c * ∑ p ∈ range D, en w j (J p) α * ∑ q ∈ range D, en u a (A p) q * rw' w j m (J q)
  | pl c _ D u a A f s o => Int.mul (c α) (Int.mul (Int.subNatNat (spread u (Nat.mul w s) a (A (f α)) D) (geo (Nat.mul w s) (Nat.pow 2 a) D)) (two w (o α)))
  | pg c _ D u a A f pos => Int.mul (c α) (total (fun q => Int.mul (en u a (A (f α)) q) (two w (pos q α))) D)
  | dg c _ σ => Int.mul (c α) (two w (σ α))
def sem (w : ℕ) (α β : ℕ) : Tm → ℤ
  | cj c D u a A j J => c * ∑ p ∈ range D, en w j (J p) α * ∑ q ∈ range D, en u a (A p) q * en w j (J q) β
  | pl c _ D u a A f s o => c α * ∑ q ∈ range D, if β = o α + s*q then en u a (A (f α)) q else 0
  | pg c _ D u a A f pos => c α * ∑ q ∈ range D, if β = pos q α then en u a (A (f α)) q else 0
  | dg c _ σ => c α * if β = σ α then 1 else 0
def bnd : Tm → ℕ
  | cj c D _ a _ j _ => Nat.mul (Int.natAbs c) (Nat.mul D (Nat.mul (Nat.pow 2 j) (Nat.mul D (Nat.mul (Nat.pow 2 a) (Nat.pow 2 j)))))
  | pl _ cb D _ a _ _ _ _ => Nat.mul cb (Nat.mul D (Nat.pow 2 a))
  | pg _ cb D _ a _ _ _ => Nat.mul cb (Nat.mul D (Nat.pow 2 a))
  | dg _ cb _ => cb
/-- Conditions on the data. -/
noncomputable def good (w m : ℕ) : Tm → Bool
  | cj _ D _ _ _ j J => cond (Nat.ble (Nat.succ j) w) (cond (Nat.ble (Nat.mul (Nat.mul m m) (Nat.pow 2 (Nat.succ j))) (Nat.pow 2 w))
      (every (fun q => fit w j m (J q)) D) false) false
  | pl c cb D _ _ _ _ s o => cond (Nat.ble 1 (Nat.mul w s)) (every (fun α => cond (absle (c α) cb) (Nat.ble (Nat.succ (Nat.add (o α) (Nat.mul s (Nat.sub D 1)))) m) false) m) false
  | pg c cb D _ _ _ _ pos => every (fun α => cond (absle (c α) cb) (every (fun q => Nat.ble (Nat.succ (pos q α)) m) D) false) m
  | dg c cb σ => every (fun α => cond (absle (c α) cb) (Nat.ble (Nat.succ (σ α)) m) false) m

theorem split {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by cases a <;> simp_all

theorem pg_rep {w m D : ℕ} {e : ℕ → ℤ} {c : ℤ} {cb a : ℕ} {P : ℕ → ℕ} (hc : |c| ≤ (cb:ℤ)) (he : ∀ q, |e q| ≤ 2^a) (hP : ∀ q < D, P q < m) :
    Rep w m (Int.mul c (total (fun q => Int.mul (e q) (two w (P q))) D)) (fun β => c * ∑ q ∈ range D, if β = P q then e q else 0) ((Nat.mul cb (Nat.mul D (Nat.pow 2 a)) : ℕ):ℤ) := by
  have s1 : Block.Rep w m _ _ (D*2^a) := Rep.total (n := D) (w := w) (m := m) (f := fun q => Int.mul (e q) (two w (P q))) fun q hq => Rep.single (hP q hq) (he q)
  refine (s1.smul hc).mono (le_of_eq ?_)
  show _ = ((cb * (D * 2^a) : ℕ):ℤ)
  push_cast; rfl

theorem rep {w m : ℕ} {t : Tm} (h : t.good w m = true) {α : ℕ} (hα : α < m) :
    Rep w m (t.row w m α) (fun β => t.sem w α β) (t.bnd : ℤ) := by
  cases t with
  | cj c D u a A j J =>
    obtain ⟨h1, h2⟩ := split h
    have h2 := (split h2).2
    have hj : j < w := Nat.le_of_ble_eq_true h1
    have r : ∀ q < D, Block.Rep w m (rw' w j m (J q)) (en w j (J q)) (2^j) := fun q hq => fit_rep hj (every_eq h2 q hq)
    have s1 : ∀ p, Block.Rep w m _ _ (D*(2^a*2^j)) := fun p => Rep.total (n := D) (w := w) (m := m)
      (f := fun q => Int.mul (en u a (A p) q) (rw' w j m (J q))) fun q hq => (r q hq).smul (en_le u a (A p) q)
    have s2 : Block.Rep w m _ _ (D*(2^j*(D*(2^a*2^j)))) := Rep.total (n := D) (w := w) (m := m)
      (f := fun p => Int.mul (en w j (J p) α) (total (fun q => Int.mul (en u a (A p) q) (rw' w j m (J q))) D))
      fun p _ => (s1 p).smul (en_le w j (J p) α)
    have s3 := s2.smul (c := c) (le_refl |c|)
    have e : row w m α (cj c D u a A j J) = Int.mul c (total (fun p => Int.mul (en w j (J p) α) (total (fun q => Int.mul (en u a (A p) q) (rw' w j m (J q))) D)) D) := by
      show _ = c * _
      rw [total_eq]; show c * _ = _; congr 1
      refine sum_congr rfl fun p _ => ?_
      show _ = en w j (J p) α * _
      rw [total_eq]; rfl
    rw [e]
    refine (s3.mono (le_of_eq ?_)).congr fun β _ => rfl
    have : (bnd (cj c D u a A j J) : ℕ) = c.natAbs * (D * (2^j * (D * (2^a * 2^j)))) := rfl
    rw [this]; push_cast; rfl
  | pl c cb D u a A f s o =>
    obtain ⟨h1, h2⟩ := split h
    have h := split (every_eq h2 α hα)
    have ws : 0 < w*s := Nat.le_of_ble_eq_true h1
    have hs : 0 < s := Nat.pos_of_mul_pos_left ws
    have hP : o α + s*(D-1) < m := Nat.le_of_ble_eq_true h.2
    have k := pg_rep (w := w) (m := m) (D := D) (e := en u a (A (f α))) (P := fun q => o α + s*q) (absle_le h.1) (en_le _ _ _) fun q hq => by
      have := Nat.mul_le_mul_left s (show q ≤ D-1 by omega)
      show o α + s*q < m
      omega
    have e : row w m α (pl c cb D u a A f s o) = Int.mul (c α) (total (fun q => Int.mul (en u a (A (f α)) q) (two w (o α + s*q))) D) := by
      show c α * (Int.subNatNat (spread u (w*s) a (A (f α)) D) (geo (w*s) (Nat.pow 2 a) D) * two w (o α)) = c α * _
      rw [spread_en ws, total_eq, sum_mul]; congr 1
      refine sum_congr rfl fun q _ => ?_
      show _ = en u a (A (f α)) q * _
      rw [two_eq, two_eq, mul_assoc, ← pow_add]; congr 2; ring
    rw [e]; exact k
  | pg c cb D u a A f pos =>
    have h := split (every_eq h α hα)
    exact pg_rep (absle_le h.1) (en_le _ _ _) fun q hq => Nat.le_of_ble_eq_true (every_eq h.2 q hq)
  | dg c cb σ =>
    have h := split (every_eq h α hα)
    refine (Rep.single (w := w) (Nat.le_of_ble_eq_true h.2) (absle_le h.1)).congr fun β _ => ?_
    show (if β = σ α then c α else 0) = c α * if β = σ α then 1 else 0
    rw [mul_ite, mul_one, mul_zero]

/-- `c Jᵀ A J` as one number. -/
noncomputable def cjF (w m : ℕ) (c : ℤ) (D u a : ℕ) (A : Code) (j : ℕ) (J : Code) : ℤ :=
  Int.mul c (total (fun p => Int.mul (col w m j (J p)) (Int.subNatNat
    (Nat.add (sumN (fun q => Nat.mul (di u a (A p) q) (J q)) D) (Nat.mul (geo w (Nat.pow 2 j) m) (Nat.mul D (Nat.pow 2 a))))
    (Nat.add (Nat.mul (Nat.pow 2 a) (sumN J D)) (Nat.mul (geo w (Nat.pow 2 j) m) (sumN (di u a (A p)) D))))) D)

/-- The whole matrix as one number. -/
noncomputable def full (w m : ℕ) : Tm → ℤ
  | cj c D u a A j J => cjF w m c D u a A j J
  | pl c cb D u a A f s o => total (fun α => Int.mul ((pl c cb D u a A f s o).row w m α) (two (Nat.mul w m) α)) m
  | pg c cb D u a A f pos => total (fun α => Int.mul ((pg c cb D u a A f pos).row w m α) (two (Nat.mul w m) α)) m
  | dg c cb σ => total (fun α => Int.mul ((dg c cb σ).row w m α) (two (Nat.mul w m) α)) m

theorem rows_eq (w m : ℕ) (f : ℕ → ℤ) : total (fun α => Int.mul (f α) (two (Nat.mul w m) α)) m = ∑ α ∈ range m, f α * 2^(w*m*α) := by
  rw [total_eq]; exact sum_congr rfl fun α _ => by show f α * two (w*m) α = _; rw [two_eq]

theorem full_eq {w m : ℕ} {t : Tm} (hm : 2 ≤ m) (h : t.good w m = true) : t.full w m = ∑ α ∈ range m, t.row w m α * 2^(w*m*α) := by
  cases t with
  | pl c cb D u a A f s o => exact rows_eq w m _
  | pg c cb D u a A f pos => exact rows_eq w m _
  | dg c cb σ => exact rows_eq w m _
  | cj c D u a A j J =>
    obtain ⟨h1, h2⟩ := split h
    obtain ⟨h2, h3⟩ := split h2
    have hj : j < w := Nat.le_of_ble_eq_true h1
    have hb : m*m*2^(j+1) ≤ 2^w := Nat.le_of_ble_eq_true h2
    have inner : ∀ p, Int.subNatNat (Nat.add (sumN (fun q => Nat.mul (di u a (A p) q) (J q)) D) (Nat.mul (geo w (Nat.pow 2 j) m) (Nat.mul D (Nat.pow 2 a))))
        (Nat.add (Nat.mul (Nat.pow 2 a) (sumN J D)) (Nat.mul (geo w (Nat.pow 2 j) m) (sumN (di u a (A p)) D))) =
        ∑ q ∈ range D, en u a (A p) q * rw' w j m (J q) := by
      intro p
      have r : ∀ q, rw' w j m (J q) = (J q : ℤ) - ((geo w (Nat.pow 2 j) m : ℕ):ℤ) := fun q => Int.subNatNat_eq_coe
      rw [Int.subNatNat_eq_coe]
      set O := geo w (Nat.pow 2 j) m
      show ((sumN (fun q => di u a (A p) q * J q) D + O*(D*2^a) : ℕ):ℤ) - ((2^a*sumN J D + O*sumN (di u a (A p)) D : ℕ):ℤ) = _
      simp only [sumN_eq, r, en_eq, sub_mul, mul_sub, sum_sub_distrib, sum_const, card_range, ← mul_sum, ← sum_mul, nsmul_eq_mul]
      push_cast; ring
    show c * total (fun p => Int.mul (col w m j (J p)) _) D = _
    rw [total_eq, mul_sum]
    have key : ∀ p ∈ range D, c * Int.mul (col w m j (J p)) (Int.subNatNat (Nat.add (sumN (fun q => Nat.mul (di u a (A p) q) (J q)) D) (Nat.mul (geo w (Nat.pow 2 j) m) (Nat.mul D (Nat.pow 2 a))))
        (Nat.add (Nat.mul (Nat.pow 2 a) (sumN J D)) (Nat.mul (geo w (Nat.pow 2 j) m) (sumN (di u a (A p)) D)))) =
        ∑ α ∈ range m, c * (en w j (J p) α * ∑ q ∈ range D, en u a (A p) q * rw' w j m (J q)) * 2^(w*m*α) := by
      intro p hp
      rw [inner]
      show c * (col w m j (J p) * _) = _
      rw [col_eq hj hm hb (every_eq h3 p (mem_range.1 hp)), sum_mul, mul_sum]
      exact sum_congr rfl fun α _ => by ring
    rw [sum_congr rfl key, sum_comm]
    refine sum_congr rfl fun α _ => ?_
    show _ = c * (∑ p ∈ range D, _) * _
    rw [mul_sum, sum_mul]
end Tm

noncomputable def fullT (w m : ℕ) (ts : List Tm) : ℤ := List.rec (0:ℤ) (fun t _ ih => Int.add (t.full w m) ih) ts
def semT (w α β : ℕ) : List Tm → ℤ
  | [] => 0
  | t::ts => t.sem w α β + semT w α β ts
noncomputable def bndT (ts : List Tm) : ℕ := List.rec 0 (fun t _ ih => Nat.add t.bnd ih) ts
noncomputable def goodT (w m : ℕ) (ts : List Tm) : Bool := List.rec true (fun t _ ih => cond (t.good w m) ih false) ts

theorem fullT_eq {w m : ℕ} {ts : List Tm} (hm : 2 ≤ m) (h : goodT w m ts = true) :
    fullT w m ts = mat w m (fun α β => semT w α β ts) ∧ ∀ α < m, ∀ β < m, |semT w α β ts| ≤ (bndT ts : ℤ) := by
  induction ts with
  | nil => exact ⟨by show (0:ℤ) = _; simp [mat, semT], fun _ _ _ _ => by simp [semT, bndT]⟩
  | cons t ts ih =>
    have h := Tm.split (show cond (t.good w m) (goodT w m ts) false = true from h)
    obtain ⟨i1, i2⟩ := ih h.2
    constructor
    · show t.full w m + fullT w m ts = _
      rw [i1, Tm.full_eq hm h.1, mat, mat, ← sum_add_distrib]
      refine sum_congr rfl fun α hα => ?_
      rw [(Tm.rep h.1 (mem_range.1 hα)).1, ← add_mul, ← sum_add_distrib]
      congr 1; exact sum_congr rfl fun β _ => by rw [semT]; ring
    · intro α hα β hβ
      have b : ((bndT (t::ts) : ℕ):ℤ) = t.bnd + bndT ts := by
        have : bndT (t::ts) = t.bnd + bndT ts := rfl
        rw [this]; push_cast; rfl
      rw [semT, b]
      exact (abs_add_le _ _).trans (add_le_add ((Tm.rep h.1 hα).2 β hβ) (i2 α hα β hβ))

/-! ### Elimination -/

/-- Row `k` of `X` in units of `2^t`, rounded down, zero before place `k`; entries of `c+1` bits. -/
def pick (w m t c k : ℕ) (X : ℤ) : ℕ :=
  Nat.land (Nat.add (Nat.shiftLeft (Nat.shiftRight (Int.toNat (Int.add X (Int.ofNat (geo w (Nat.pow 2 (Nat.add c t)) (Nat.mul m m)))))
    (Nat.add (Nat.mul w (Nat.add (Nat.mul m k) k)) t)) (Nat.mul w k)) (geo w (Nat.pow 2 c) k)) (geo w (Nat.sub (Nat.pow 2 (Nat.succ c)) 1) m)
/-- `2^t` over the pivot. -/
def wgt (w m t c k N : ℕ) : ℕ := (fun p => Nat.div (Nat.pow 2 t) (cond (Nat.ble m p) p m)) (Nat.sub (di w c N k) (Nat.pow 2 c))
def step (w m t c k : ℕ) (X : ℤ) : ℤ :=
  (fun N => Int.sub X (Int.mul (Int.ofNat (wgt w m t c k N)) (Int.mul (col w m c N) (rw' w c m N)))) (pick w m t c k X)
noncomputable def run (w m t c : ℕ) (X : ℤ) (n : ℕ) : ℤ := Nat.rec X (fun k ih => step w m t c k ih) n

theorem wgt_le (w m t c k N : ℕ) (hm : 0 < m) : wgt w m t c k N ≤ 2^t/m := by
  show 2^t/(cond (Nat.ble m _) _ m) ≤ _
  cases h : Nat.ble m (Nat.sub (di w c N k) (Nat.pow 2 c)) with
  | true => exact Nat.div_le_div_left (Nat.le_of_ble_eq_true h) hm
  | false => exact le_rfl

theorem mat_sub (w m : ℕ) (A B : ℕ → ℕ → ℤ) : mat w m A - mat w m B = mat w m fun i j => A i j - B i j := by
  simp only [mat, sub_mul, sum_sub_distrib]
theorem mat_smul (w m : ℕ) (c : ℤ) (A : ℕ → ℕ → ℤ) : c * mat w m A = mat w m fun i j => c * A i j := by
  simp only [mat, mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem run_eq {w m t c : ℕ} (hc : c < w) (hm : 2 ≤ m) (hb : m*m*2^(c+1) ≤ 2^w) (X : ℤ) (n : ℕ) :
    run w m t c X n = X - mat w m fun i j => ∑ k ∈ range n, (wgt w m t c k (pick w m t c k (run w m t c X k)) : ℤ) *
      (en w c (pick w m t c k (run w m t c X k)) i * en w c (pick w m t c k (run w m t c X k)) j) := by
  induction n with
  | zero => show X = _; simp [mat]
  | succ n ih =>
    set N := pick w m t c n (run w m t c X n) with hN
    have f : fit w c m N = true := by
      have : N &&& geo w (Nat.sub (Nat.pow 2 (Nat.succ c)) 1) m = N := by
        show (_ &&& geo w (Nat.sub (Nat.pow 2 (Nat.succ c)) 1) m) &&& geo w (Nat.sub (Nat.pow 2 (Nat.succ c)) 1) m = _
        rw [Nat.and_assoc, Nat.and_self]; rfl
      have this : Nat.land N (geo w (Nat.sub (Nat.pow 2 (Nat.succ c)) 1) m) = N := this
      show Nat.beq (Nat.land N (geo w (Nat.sub (Nat.pow 2 (Nat.succ c)) 1) m)) N = true
      rw [this]; exact Nat.beq_refl _
    have e : run w m t c X (n+1) = run w m t c X n - (wgt w m t c n N : ℤ) * (col w m c N * rw' w c m N) := rfl
    rw [e, col_eq hc hm hb f, (fit_rep hc f).1, mat_outer, mat_smul]
    conv_lhs => rw [ih]
    rw [sub_sub]; congr 1
    simp only [mat, ← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun i _ => by congr 1; exact sum_congr rfl fun j _ => by rw [sum_range_succ]

/-- All entries of `X` lie between `-2^(t+1)` and `2^(t+1)`. -/
def small (w m t : ℕ) (X : ℤ) : Bool :=
  (fun Z B : ℕ => cond (nonneg Z (Int.add (Int.ofNat B) X)) (nonneg Z (Int.sub (Int.ofNat B) X)) false)
    (geo w (Nat.pow 2 (Nat.sub w 1)) (Nat.mul m m)) (geo w (Nat.pow 2 (Nat.succ t)) (Nat.mul m m))

/-- A bound for every number that occurs at the end. -/
noncomputable def size (m b t c : ℕ) (ts : List Tm) : ℕ :=
  Nat.add (Nat.pow 2 (Nat.succ t)) (Nat.add (Nat.add (Nat.mul (Nat.pow 2 b) (bndT ts)) (Nat.mul m (Nat.pow 2 (Nat.succ t))))
    (Nat.mul m (Nat.mul (Nat.div (Nat.pow 2 t) m) (Nat.mul (Nat.pow 2 c) (Nat.pow 2 c)))))

/-- **The test**: `2^b M - m 2^(t+1)` is eliminated. -/
noncomputable def chk (w m : ℕ) (ts : List Tm) (b t c : ℕ) : Bool :=
  cond (Nat.ble 2 m) (cond (Nat.ble (Nat.succ c) w) (cond (Nat.ble (Nat.mul (Nat.mul m m) (Nat.pow 2 (Nat.succ c))) (Nat.pow 2 w)) (cond (goodT w m ts)
    (cond (Nat.ble (Nat.succ (size m b t c ts)) (Nat.pow 2 (Nat.sub w 1)))
      (small w m t (run w m t c (Int.sub (Int.mul (Int.ofNat (Nat.pow 2 b)) (fullT w m ts)) (Int.ofNat (geo (Nat.mul w (Nat.succ m)) (Nat.mul m (Nat.pow 2 (Nat.succ t))) m))) m))
    false) false) false) false) false

theorem sound {w m b t c : ℕ} {ts : List Tm} (h : chk w m ts b t c = true) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range m, ∑ j ∈ range m, (semT w i j ts : ℝ) * (v i * v j) := by
  obtain ⟨g1, h⟩ := Tm.split h
  obtain ⟨g2, h⟩ := Tm.split h
  obtain ⟨g3, h⟩ := Tm.split h
  obtain ⟨g4, h⟩ := Tm.split h
  obtain ⟨g5, h⟩ := Tm.split h
  have hm : 2 ≤ m := Nat.le_of_ble_eq_true g1
  have hc : c < w := Nat.le_of_ble_eq_true g2
  have hb : m*m*2^(c+1) ≤ 2^w := Nat.le_of_ble_eq_true g3
  have hw : 0 < w := by omega
  obtain ⟨f1, f2⟩ := fullT_eq hm g4
  have sz : ((2^(t+1) + ((2^b*bndT ts + m*2^(t+1)) + m*(2^t/m*(2^c*2^c))) : ℕ) : ℤ) < 2^(w-1) := by
    have : 2^(t+1) + ((2^b*bndT ts + m*2^(t+1)) + m*(2^t/m*(2^c*2^c))) < 2^(w-1) := Nat.le_of_ble_eq_true g5
    exact_mod_cast this
  set X0 := Int.sub (Int.mul (Int.ofNat (Nat.pow 2 b)) (fullT w m ts)) (Int.ofNat (geo (Nat.mul w (Nat.succ m)) (Nat.mul m (Nat.pow 2 (Nat.succ t))) m)) with hX0
  set C : ℕ → ℕ → ℤ := fun k => en w c (pick w m t c k (run w m t c X0 k)) with hC
  set σ : ℕ → ℤ := fun k => (wgt w m t c k (pick w m t c k (run w m t c X0 k)) : ℤ) with hσ
  set R : ℕ → ℕ → ℤ := fun i j => (2^b * semT w i j ts - (if j = i then (m:ℤ)*2^(t+1) else 0)) - ∑ k ∈ range m, σ k * (C k i * C k j) with hR
  have xe : run w m t c X0 m = mat w m R := by
    rw [run_eq hc hm hb X0 m, ← mat_sub]
    congr 1
    show ((2^b : ℕ):ℤ) * fullT w m ts - ((geo (Nat.mul w (Nat.succ m)) (m*2^(t+1)) m : ℕ):ℤ) = _
    rw [f1, mat_diag hw, mat_smul, mat_sub]
    push_cast; rfl
  have p0 : (0:ℤ) ≤ m*2^(t+1) := by positivity
  have rb : ∀ i < m, ∀ j < m, |R i j| ≤ (((2^b*bndT ts + m*2^(t+1)) + m*(2^t/m*(2^c*2^c)) : ℕ):ℤ) := by
    intro i hi j hj
    push_cast
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^b)]
      exact mul_le_mul_of_nonneg_left (f2 i hi j hj) (by positivity)
    · split_ifs
      · rw [abs_of_nonneg p0]
      · rw [abs_zero]; exact p0
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => ?_).trans (by rw [sum_const, card_range, nsmul_eq_mul]))
      show |σ k * (C k i * C k j)| ≤ 2^t/m*(2^c*2^c)
      rw [abs_mul, abs_mul]
      have s1 : |σ k| ≤ 2^t/m := by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        have := wgt_le w m t c k (pick w m t c k (run w m t c X0 k)) (by omega)
        exact_mod_cast this
      exact mul_le_mul s1 (mul_le_mul (en_le _ _ _ _) (en_le _ _ _ _) (abs_nonneg _) (by positivity)) (by positivity) (le_trans (abs_nonneg _) s1)
  have rR := mat_rep (w := w) rb
  have rB : Block.Rep w (m*m) ((geo w (2^(t+1)) (m*m) : ℕ):ℤ) (fun _ => 2^(t+1)) (2^(t+1)) := by
    refine ⟨?_, fun _ _ => by rw [abs_of_nonneg (by positivity)]⟩
    rw [geo_eq hw]; push_cast; rfl
  rw [xe] at h
  obtain ⟨k1, k2⟩ := Tm.split (show cond _ _ false = true from h)
  push_cast at sz
  have q1 := nonneg_sound hw (rB.add rR) (by push_cast; linarith) k1
  have q2 := nonneg_sound hw (rB.sub rR) (by push_cast; linarith) k2
  have key : ∀ i < m, ∀ j < m, |R i j| ≤ 2^(t+1) := by
    intro i hi j hj
    have hn : m*i+j < m*m := by nlinarith
    have a1 := q1 _ hn
    have a2 := q2 _ hn
    simp only [Nat.mul_add_div (show 0 < m by omega), Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at a1 a2
    rw [abs_le]; constructor <;> linarith
  have p := psd (T := fun i j => 2^b * semT w i j ts) (C := C) (σ := σ) (β := 2^(t+1)) (n := m) (by positivity) (fun _ _ => Int.natCast_nonneg _) key v
  have e : ∑ i ∈ range m, ∑ j ∈ range m, ((2^b * semT w i j ts : ℤ):ℝ) * (v i * v j) =
      2^b * ∑ i ∈ range m, ∑ j ∈ range m, (semT w i j ts : ℝ) * (v i * v j) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [e] at p
  exact nonneg_of_mul_nonneg_right p (by positivity)

end Theory.KitaevCut.Cert
