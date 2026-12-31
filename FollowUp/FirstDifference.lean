module

public import FollowUp.DecimalTheorem

/-!
# The first position affected by the second rule

The first exclusive output is 900m+37 for m ≡ 3 modulo 100.
The one-rule and two-rule sets agree below that position and
disagree there, so the agreement length is unbounded in this family.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Several

variable {a b : ℕ → ℤ} {F G : Form} {X : ℤ}

/-- Before the first exclusive output, the runs agree term by term. -/
theorem same_prefix (hf : F.d = 1) (p : Positive F) (q : Forward G)
    (h : Run F G a) (r : F.Run b)
    (old : ∀ y < X, Output G a y → Output F a y) (i : ℕ)
    (early : a i < X ∨ b i < X) : a i = b i := by
  have fwd : Forward F := ⟨p.wide,fun _ pos k _ hx => p.above pos k hx⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [h.first,p.first_term r]
    | succ i =>
      have same (j : ℕ) (lt : j < i+1) : a j = b j :=
        ih j lt (early.imp (fun e => (h.inc lt).trans e) (fun e => (r.inc lt).trans e))
      have prev := same i (by omega)
      have ok := (short hf i b (a (i+1))).mp (((h.accepts (i+1) (by omega)).1).transfer same)
      have small : b (i+1) ≤ a (i+1) := by
        have lo := h.inc (show i < i+1 by omega)
        simpa only [hf] using r.least i (a (i+1)) (by simpa [hf,← prev] using lo) ok
      by_contra bad
      have lo : a i < b (i+1) := by rw [prev]; exact r.inc (by omega)
      have out : Output F a (b (i+1)) := by
        rcases h.skipped fwd q lo (by omega) with ⟨j,_,e⟩|⟨j,_,e⟩
        · exact ⟨j,e⟩
        exact old _ (by omega) ⟨j,e⟩
      obtain ⟨j,eq⟩ := out
      have low : a (j+1) < F.value a j := by
        simpa only [Form.value,hf] using p.above h.pos j (h.pos (j+1))
      have lt : j+1 < i+1 := h.inc.lt_iff_lt.mp (by omega)
      rw [Positive.pair hf,same j (by omega),same (j+1) lt,← Positive.pair hf] at eq
      exact r.avoids j (i+1) eq

theorem first_change (hf : F.d = 1) (p : Positive F) (q : Forward G)
    (h : Run F G a) (r : F.Run b)
    (old : ∀ y < X, Output G a y → Output F a y) (pos : 0 < X)
    (new : Output G a X ∧ ¬ Output F a X) :
    (∀ y < X, Occurs a y ↔ Occurs b y) ∧ ¬ Occurs a X ∧ Occurs b X := by
  have agree := same_prefix hf p q h r old
  refine ⟨?_,h.swap.omit q new.1,?_⟩
  · intro y hy
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,(agree i (Or.inl hy)).symm⟩
    rintro ⟨i,rfl⟩
    exact ⟨i,agree i (Or.inr hy)⟩
  by_contra no
  obtain ⟨j,eq⟩ := (p.holes r pos).mp no
  have e := (p.forward r j).trans_eq eq
  apply new.2
  refine ⟨j,?_⟩
  rw [Positive.pair hf,agree j (Or.inr ((r.inc (by omega)).trans e)),
    agree (j+1) (Or.inr e),← Positive.pair hf]
  exact eq

end Greedy.Several

namespace Greedy.Decimal
open Several

variable {m : ℕ} {a b : ℕ → ℤ}

theorem earliest (hm : m%100 = 3) (h : Process m a) {x : ℤ}
    (special : Output (G m) a x ∧ ¬ Output F a x) :
    900*(m:ℤ)+37 ≤ x := by
  have last : m%10 = 3 := by omega
  obtain ⟨y,hy,miss,rfl⟩ := (exclusive_iff last h).mp special
  have p : 0 < m := by omega
  have e := ends p h (by positivity) miss
  have bound : 9 ≤ y := by
    by_contra! low
    have mod := mod10 last y
    unfold End at e
    have eight : y = 8 := by omega
    subst y
    let z := (m:ℤ)*8/10
    have eq : (m:ℤ)*8 = 10*z+4 := by unfold z; omega
    rw [eq] at miss
    have no := (miss4 last h (x := z) (by unfold z; omega)).mp miss
    have impossible := ends p h no.1 no.2
    unfold End z at impossible
    omega
  have larger := mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg m)
  linarith

theorem first_difference (hm : m%100 = 3) (h : Process m a) (r : F.Run b) :
    (∀ y : ℤ, y < 900*(m:ℤ)+37 → (Occurs a y ↔ Occurs b y)) ∧
    ¬ Occurs a (900*(m:ℤ)+37) ∧ Occurs b (900*(m:ℤ)+37) := by
  apply first_change rfl positiveF (forwardG m) h r _ (by omega)
  · rw [show 900*(m:ℤ)+37 = 100*((m:ℤ)*(100*((0:ℕ):ℤ)+9))+37 by push_cast; ring]
    exact second_stream hm h 0
  intro y lo out
  exact Classical.byContradiction fun no => lo.not_ge (earliest hm h ⟨out,no⟩)

end Greedy.Decimal
