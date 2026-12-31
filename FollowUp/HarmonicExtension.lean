module

public import FollowUp.HarmonicFixed

/-!
# Appending a new geometric tail beyond the requested interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

/-- The interval version of the three short exclusions. -/
def ShortFree (A : Finset ℕ) : Prop :=
  ∀ l h, 2 ≤ (Icc l h ∩ A).card → (Icc l h ∩ A).card ≤ 4 →
    (∑ x ∈ Icc l h ∩ A, x) ∉ A

namespace Tail

noncomputable section
variable (A : Finset ℕ) (N : ℕ)

def start := 5 * (A.sup id + N + 1)

def seq (i : ℕ) :=
  if h : i < A.card then A.orderEmbOfFin rfl ⟨i,h⟩
  else start A N * 5^(i-A.card)

variable {A N} {i j : ℕ}

theorem initial (N : ℕ) (h : i < A.card) : seq A N i ∈ A := by
  simp only [seq,dite_eq_left h]
  exact A.orderEmbOfFin_mem rfl _

theorem enumerate (N : ℕ) {x : ℕ} (hx : x ∈ A) :
    ∃ i < A.card, seq A N i = x := by
  have hr : x ∈ Set.range (A.orderEmbOfFin (k := A.card) rfl) := by
    rw [A.range_orderEmbOfFin]
    exact hx
  obtain ⟨j,e⟩ := hr
  exact ⟨j.val,j.isLt,by simpa only [seq,dite_eq_left j.isLt] using e⟩

theorem late (N : ℕ) (h : A.card ≤ i) : start A N ≤ seq A N i := by
  simp only [seq,dite_eq_right (Nat.not_lt.mpr h)]
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem step (N : ℕ) (h : A.card ≤ i+1) : 4 * seq A N i < seq A N (i+1) := by
  by_cases p : i < A.card
  · have l : seq A N i ≤ A.sup id := le_sup (f := id) (initial N p)
    have r := late N h
    unfold start at r
    omega
  · simp only [seq,dite_eq_right p,dite_eq_right (Nat.not_lt.mpr h)]
    rw [show i+1-A.card = (i-A.card)+1 by omega,pow_succ,← mul_assoc (start A N)]
    have u : 0 < start A N * 5^(i-A.card) := by unfold start; positivity
    omega

theorem mono (A : Finset ℕ) (N : ℕ) : StrictMono (seq A N) := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h : i+1 < A.card
  · have l : i < A.card := by omega
    simp only [seq,dite_eq_left l,dite_eq_left h]
    exact (A.orderEmbOfFin rfl).strictMono (show (⟨i,l⟩ : Fin A.card) < ⟨i+1,h⟩ by
      exact Nat.lt_succ_self i)
  · have := step (A := A) (i := i) N (by omega)
    omega

def stream (N : ℕ) (pos : ∀ x ∈ A, 0 < x) : Stream where
  val := seq A N
  inc := mono A N
  pos := by
    intro j
    by_cases h : j < A.card
    · exact pos _ (initial N h)
    · have t := late (i := j) (A := A) N (by omega)
      unfold start at t
      omega

variable {pos : ∀ x ∈ A, 0 < x}

theorem large (N : ℕ) (pos : ∀ x ∈ A, 0 < x) (lt : i < j) (hj : A.card ≤ j) :
    4 * stream N pos i < stream N pos j := by
  obtain _|j := j
  · omega
  have l := (mono A N).monotone (show i ≤ j by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 l) (step N hj)

theorem same (N : ℕ) (pos : ∀ x ∈ A, 0 < x) {x : ℕ} (le : x ≤ N) :
    (stream N pos).has x ↔ x ∈ A := by
  constructor
  · rintro ⟨j,e⟩
    change seq A N j = x at e
    by_cases h : j < A.card
    · exact e ▸ initial N h
    · have t := late (i := j) (A := A) N (by omega)
      unfold start at t
      omega
  · intro h
    obtain ⟨i,_,e⟩ := enumerate N h
    exact ⟨i,e⟩

end
end Tail

end Greedy.Harmonic
