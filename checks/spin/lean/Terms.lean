import Selection
import Column

/-! Decomposing the packed test into integer inequalities at individual entries. -/

set_option autoImplicit false
namespace Theory.KitaevBatch
open Finset

variable {m i j : ℕ} {p : Layout} {w : Witness} {a : Endpoint} {t : ℤ}

def leftRow (m : ℕ) (t : ℤ) (x : Code) (i j : ℕ) :=
  (∑ k ∈ range m, times t k i * val (x (turn k i)) j) + times t m i * val (x i) j

def rightRow (m : ℕ) (t : ℤ) (x : Code) (i j : ℕ) :=
  (∑ k ∈ range m, times t k j * val (x i) (turn k j)) + times t m j * val (x i) j

def flow (m : ℕ) (b : Code) (i j : ℕ) :=
  (if phase m i = phase m j then rep m b i j else 0) -
  (if i%2 = j%2 then val (b (i/2)) (j/2) else 0)

def insert (s : Code) (i j : ℕ) :=
  if i%2 = j%2 then val (s (flip (i/2))) (j/2) + val (s (i/2)) (flip (j/2)) else 0

def raw (m : ℕ) (w : Witness) (a : Endpoint) (t : ℤ) (i j : ℕ) :=
  leftRow m t w.d i j + rightRow m t w.d i j + t * sg i * insert w.s i j +
    200000 * flow m a.b i j - if j = i then 200000+reserve else 0

theorem left_eq (hp : layoutTest m p = true) (h : Fixed m w) (hi : i < 2^m) (t : ℤ) :
    sumI (fun k => times t k i * decode (2^m) (w.d (turn k i))) m +
       times t m i * decode (2^m) (w.d i) = enc (2^m) (leftRow m t w.d i) := by
  unfold leftRow
  rw [enc_add, enc_sum (2^m) m (fun k j => times t k i * val (w.d (turn k i)) j),
    sumI_eq, decode_eq (h.d _ hi).1, enc_mul]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [decode_eq (h.d _ (turnBound hp (mem_range.mp hk) hi)).1, enc_mul]

theorem right_terms (hp : layoutTest m p = true) (h : Fixed m w) (hi : i < 2^m) (t : ℤ) :
    sumI (fun k => rightTerm m p t k ((p.toggles k).eval (w.d i))) m +
       rightTerm m p t m (w.d i) = enc (2^m) (rightRow m t w.d i) := by
  unfold rightRow
  rw [enc_add, enc_sum (2^m) m (fun k j => times t k j * val (w.d i) (turn k j)),
      sumI_eq, right_eq hp le_rfl (h.d _ hi).1]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [right_eq hp hk'.le (toggle_bound hp hk' _)]
  exact enc_congr fun j hj => by rw [val_toggle hp hk' hj]

theorem div_turn (i : ℕ) : turn 1 i / 2 = flip (i/2) := by
  rw [turn, turn]
  omega

theorem flow_eq {b : Code} (hm : 1 ≤ m) (hp : layoutTest m p = true)
    (hb : ∀ k < 2^(m-1), Good (2^(m-1)) (b k)) (hi : i < 2^m) :
    selected (2^m) (repeatRow m b i) ((p.par m).choose (phase m i == 1)) -
      selected (2^m) (stretched m p b i) ((p.par 1).choose (sg i == 1)) =
      enc (2^m) (flow m b i) := by
  have hs {l : ℕ} (hl : l < 2^m) := stretch_spec (b := b) (i := i) hm hp (hb _ (div_lt hm hi)).1 hl
  rw [selected_same hp le_rfl (repeat_spec hm hb i hi).1, selected_first hm hp (hs hi).1, ← enc_sub]
  refine enc_congr fun j hj => ?_
  rw [(repeat_spec hm hb i hj).2, (hs hj).2]
  rfl

theorem insert_eq (hm : 2 ≤ m) (hp : layoutTest m p = true) (h : Fixed m w) (hi : i < 2^m) :
    selected (2^m) (stretched m p w.s (turn 1 i)) ((p.par 1).choose (sg i == 1)) +
      selected (2^m) ((p.toggles 1).eval (stretched m p w.s i)) ((p.par 1).choose (sg i == 1)) =
      enc (2^m) (insert w.s i) := by
  have hm' : 1 ≤ m := by omega
  have ht : 1 < m := hm
  have hs (k : ℕ) (hk : k < 2^m) {l : ℕ} (hl : l < 2^m) := stretch_spec (b := w.s) (i := k) hm' hp (h.s _ (div_lt hm' hk)).1 hl
  have hi' := turnBound hp ht hi
  rw [selected_first hm' hp (hs _ hi' hi).1,
      selected_first hm' hp (toggle_bound hp ht _), ← enc_add]
  refine enc_congr fun j hj => ?_
  rw [val_toggle hp ht hj, (hs _ hi' hj).2, (hs _ hi (turnBound hp ht hj)).2, div_turn, div_turn]
  unfold insert
  split <;> simp

theorem diag_eq (hi : i < 2^m) (c : ℤ) :
    c * (powR i : ℤ) = enc (2^m) (fun j => if j = i then c else 0) := by
  simp [enc, ite_mul, hi, powR_eq]

theorem terms_eq (hm : 2 ≤ m) (hp : layoutTest m p = true) (h : Fixed m w)
    (hb : ∀ k < 2^(m-1), Good (2^(m-1)) (a.b k)) (hi : i < 2^m) (t : ℤ) :
    terms m p w a t i = enc (2^m) (raw m w a t i) := by
  unfold terms raw
  dsimp only
  rw [left_eq hp h hi, right_terms hp h hi, flow_eq (by omega) hp hb hi,
    insert_eq hm hp h hi, diag_eq hi, enc_sub, enc_add, enc_add, enc_add, enc_mul, enc_mul]

theorem endpoint_good (hm : 1 ≤ m) (ha : every (endpointRow m p w a t) (2^m) = true) :
    ∀ k < 2^(m-1), Good (2^(m-1)) (a.b k) := by
  intro k hk
  have h := every_spec.mp ha (2*k) (by have := dbl hm; omega)
  rw [endpointRow, Bool.and_eq_true, Nat.mul_div_cancel_left _ (by decide)] at h
  exact good h.1

end Theory.KitaevBatch
