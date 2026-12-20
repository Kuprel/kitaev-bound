import BatchData

/-! Precompute the column sum and expand the dot product. Equality of the resulting
functions is checked by reflexivity before using them for any endpoint proofs. -/

set_option autoImplicit false
namespace Theory.KitaevBatch

structure Cache where
  total : Nat
  dot : Nat → Nat

noncomputable def Columns.cache (a : Columns) : Cache :=
  ⟨a.fold id, fun i => a.fold (fun x => Nat.mul (field x i) x)⟩

def quickProduct (d : Nat) (c : Cache) (i : Nat) : Int :=
  let rowSum := c.total
  (c.dot i : Int) - ((bias * (rowSum + field rowSum i * ones d) : Nat) : Int) +
    ((d*bias*bias*ones d : Nat) : Int)

def quickRow (m : Nat) (p : Layout) (w : Witness) (a : Endpoint) (t : Int) (c : Cache) (i : Nat) : Bool :=
  fits (2^(m-1)) bias (a.b (i/2)) &&
    near (2^m) (scale * terms m p w a t i - quickProduct (2^m) c i)

theorem quick_eq {m : Nat} {p : Layout} {w : Witness} {a : Endpoint} {t : Int} {c : Cache}
    (h : c = a.g.cache) : quickRow m p w a t c = endpointRow m p w a t := by
  subst c
  rfl

noncomputable def quickValid (d mask : Nat) (a : Columns) : Bool :=
  a.fold (fun _ => 1) == d &&
    a.fold (fun x => if (Nat.land x mask == x) then 0 else 1) == 0

theorem valid_of_quick {d mask : Nat} {a : Columns}
    (h : mask = (2*bias-1)*ones d)
    (hv : quickValid d mask a = true) : a.valid d = true := by
  subst mask
  exact hv

theorem rows_of_quick {m : Nat} {p : Layout} {w : Witness} {a : Endpoint} {t : Int} {c : Cache}
    (h : c = a.g.cache) (hr : every (quickRow m p w a t c) (2^m) = true) :
    every (endpointRow m p w a t) (2^m) = true := by
  rwa [quick_eq h] at hr

end Theory.KitaevBatch
