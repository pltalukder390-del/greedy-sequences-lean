module

public import Conjectures.Dyadic.Row

/-!
# Mesh halving

A stage in mesh 2m consists of m copies of the same row. It starts
with 2m rows of prescribed notches and ends with m rows of notches
at mesh m. The even ones are inherited, the odd ones are new.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Dyadic

theorem notches_iff (h q x : ℤ) :
    notches h q x ↔ ∃ l : ℤ, 0 < l ∧ l < q ∧ x = l*h-1 := by
  constructor
  · rintro ⟨i,hi,hi',hx⟩
    exact ⟨i+1,by omega,by omega,by linarith⟩
  · rintro ⟨l,hl,hl',hx⟩
    exact ⟨l-1,by omega,by omega,by linarith⟩

theorem halve (m q x : ℤ) :
    notches m (2*q) x ↔ notches (2*m) q x ∨ extra m q x := by
  rw [notches_iff, notches_iff]
  constructor
  · rintro ⟨l,hl,hl',rfl⟩
    rcases Int.emod_two_eq_zero_or_one l with he | ho
    · refine .inl ⟨l / 2,by omega,by omega,?_⟩
      have : l = 2*(l/2) := by omega
      conv => lhs; rw [this]
      ring
    · refine .inr ⟨l / 2,by omega,by omega,?_⟩
      have : l = 2*(l/2)+1 := by omega
      change l*m-1 - l/2*(2*m) = m-1
      conv => lhs; lhs; rw [this]
      ring
  · rintro (⟨i,hi,hi',hx⟩ | ⟨i,hi,hi',hx⟩)
    · exact ⟨2*i,by omega,by omega,by linarith⟩
    · exact ⟨2*i+1,by omega,by omega,by linarith⟩

/-- The notches sent one row forward are redundant, including at the
boundary of the two groups of m rows. -/
private theorem redundant {m : ℤ} (hm : 1 ≤ m) (b : ℤ) (A : ℤ → Prop) (x : ℤ) :
    tiles m b A (x-b) → tiles (2*m) b A x := by
  rintro ⟨i,hi,hi',hx⟩
  refine ⟨i+1,by omega,by omega,?_⟩
  convert hx using 1
  ring

private theorem ledger {m : ℤ} (hm : 1 ≤ m) (b : ℤ) (A D E : ℤ → Prop) (x : ℤ) :
    (tiles (2*m) b A x ∨
      tiles m b (fun y => D y ∨ A (y-b) ∨ E (y-m*b)) x) ↔
    tiles m b (fun y => A y ∨ D y) x ∨
      tiles m b (fun y => A y ∨ E y) (x-m*b) := by
  have hsplit : tiles (2*m) b A x ↔ tiles m b A x ∨ tiles m b A (x-m*b) := by
    rw [two_mul, tiles_add (show 0 ≤ m by omega) (by omega)]
  have aux := fun h => hsplit.mp (redundant hm b A x h)
  rw [hsplit, tiles_or m b D, tiles_or, tiles_shift, tiles_shift, tiles_or, tiles_or]
  tauto

/-- Processing exactly m rows converts the entire remaining grid to
the next, twice-as-fine mesh. -/
theorem stage {m q : ℕ} {P : ℤ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hp : (2*(m : ℤ))*q = P+1) :
    Balance P (rep (row (2*m) q) m)
      (tiles (2*m : ℤ) (2*P-1) (notches (2*m) q))
      (tiles m (2*P-1) (notches m (2*q))) := by
  intro x
  have hh : 2 ≤ 2*m := by omega
  have he : ((2*m : ℕ) : ℤ) = 2*(m : ℤ) := by simp
  have hp' : ((2*m : ℕ) : ℤ)*q = P+1 := by rw [he, hp]
  have hi : Hit P (row (2*m) q) = fun y => bands P (2*m) q y ∨
      notches (2*m) q (y-(2*P-1)) ∨ extra m q (y-m*(2*P-1)) := by
    funext y
    simpa only [he] using propext (hit_row hh hq hp' he y)
  have hs : Skip (row (2*m) q) = fun y => notches (2*m) q y ∨ bands P (2*m) q y := by
    funext y
    simpa only [he] using propext (skip_row hh hq hp' y)
  have hn : notches m (2*q) = fun y => notches (2*m) q y ∨ extra m q y :=
    funext fun y => propext (halve m q y)
  unfold Hit Skip at *
  rw [mark_rep, mark_rep, sum_rep, hi, hs, hn, row_sum hh hq hp']
  exact ledger (by omega : 1 ≤ (m : ℤ)) _ _ _ _ _

/-- The only pending points after the tail, expressed from the next origin. -/
def carry (P x : ℤ) : Prop := ∃ l : ℤ, 0 < l ∧ 2*l < P+1 ∧ x = P+2*l-1

/-- The tail of twos consumes the first row of notches. Its emissions
coincide with the second row, which is absorbed by the next period. -/
theorem finish {q : ℕ} {P : ℤ} (hq : 1 ≤ q) (hp : 2*(q : ℤ) = P+1) :
    Balance P (rep [2] (q-1)) (tiles 2 (2*P-1) (notches 2 q)) (carry P) := by
  intro x
  have hs : Skip (rep [2] (q-1)) x ↔ notches 2 q x := by
    rw [Skip, mark_rep, Nat.cast_sub hq]
    simp only [notches, tiles, Nat.cast_one, List.sum_cons, List.sum_nil, add_zero, Mark,
      or_false]
    exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ => by omega
  have hi : Hit P (rep [2] (q-1)) x ↔ notches 2 q (x-(2*P-1)) := by
    rw [Hit, mark_rep, Nat.cast_sub hq]
    simp only [notches, tiles, Nat.cast_one, List.sum_cons, List.sum_nil, add_zero, Mark,
      or_false]
    exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ => by omega
  have hc : carry P (x-(rep [2] (q-1)).sum) ↔ notches 2 q (x-(2*P-1)) := by
    rw [notches_iff, sum_rep, Nat.cast_sub hq]
    simp only [carry, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one]
    exact exists_congr fun i => by omega
  have h2 : tiles 2 (2*P-1) (notches 2 q) x ↔
      notches 2 q x ∨ notches 2 q (x-(2*P-1)) := by
    simpa using tiles_add (by decide : (0:ℤ) ≤ 1) (by decide : (0:ℤ) ≤ 1)
      (2*P-1) (notches 2 q) x
  rw [hs, hi, hc, h2, or_assoc, or_self]

end Greedy.Dyadic
