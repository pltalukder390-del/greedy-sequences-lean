module

public import FollowUp.BandRepair
public import Mathlib.Tactic.Linarith

/-!
# Coherent choices from overlapping finite lists

Each site has a nonempty menu D and a preferred subset B. A common
priority order makes the choices coherent. Double counting constructs
choices whose total reward is at least the prescribed integral score.
No probability space or division is needed.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

variable {α β : Type} [DecidableEq β]

structure Coherent (X : Finset α) (D : α → Finset β) (win : α → β) : Prop where
  mem : ∀ x ∈ X, win x ∈ D x
  agree : ∀ x ∈ X, ∀ y ∈ X, win x ∈ D y → win y ∈ D x → win x = win y

def award (B : α → Finset β) (P : ℕ) (win : α → β) (x : α) : ℕ :=
  if win x ∈ B x then P else 0

theorem sum_incidence {X : Finset α} {Y : Finset β} {D : α → Finset β}
    (h : ∀ x ∈ X, D x ⊆ Y) (c : α → ℕ) :
    (∑ t ∈ Y, ∑ x ∈ X with t ∈ D x, c x) = ∑ x ∈ X, c x * (D x).card := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have e : (Y.filter fun t => t ∈ D x) = D x := by
    ext t
    rw [mem_filter]
    exact ⟨And.right,fun p => ⟨h x hx p,p⟩⟩
  rw [← sum_filter,e]
  simp [Nat.mul_comm]

theorem first_choice {X : Finset α} {D B : α → Finset β} {c : α → ℕ} {P : ℕ}
    (hx : X.Nonempty) (avail : ∀ x ∈ X, (D x).Nonempty)
    (sub : ∀ x ∈ X, B x ⊆ D x)
    (score : ∀ x ∈ X, c x*(D x).card ≤ P*(B x).card) :
    ∃ t ∈ X.biUnion D, (∑ x ∈ X with t ∈ D x, c x) ≤ ∑ x ∈ X with t ∈ B x, P := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := avail a ha
  have ne : (X.biUnion D).Nonempty := ⟨b,mem_biUnion.mpr ⟨a,ha,hb⟩⟩
  have hd (x : α) (h : x ∈ X) : D x ⊆ X.biUnion D :=
    fun _ h' => mem_biUnion.mpr ⟨x,h,h'⟩
  have hb' (x : α) (h : x ∈ X) : B x ⊆ X.biUnion D := (sub x h).trans (hd x h)
  apply exists_le_of_sum_le ne
  rw [sum_incidence hd,sum_incidence hb']
  exact sum_le_sum score

theorem common_choice [Nonempty β] {X : Finset α} {D B : α → Finset β}
    {c : α → ℕ} {P : ℕ} (avail : ∀ x ∈ X, (D x).Nonempty)
    (sub : ∀ x ∈ X, B x ⊆ D x)
    (score : ∀ x ∈ X, c x*(D x).card ≤ P*(B x).card) :
    ∃ win, Coherent X D win ∧ (∑ x ∈ X, c x) ≤ ∑ x ∈ X, award B P win x := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with e|hx
    · subst X
      exact ⟨fun _ => Classical.arbitrary β,⟨by simp,by simp⟩,by simp⟩
    obtain ⟨t,ht,pay⟩ := first_choice hx avail sub score
    let R := X.filter (fun x => t ∉ D x)
    have ss : R ⊂ X := by
      obtain ⟨x,hx,hxt⟩ := mem_biUnion.mp ht
      apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
      exact ⟨x,hx,fun p => (mem_filter.mp p).2 hxt⟩
    obtain ⟨old,ho,paid⟩ := ih R ss (fun x h => avail x (ss.1 h)) (fun x h => sub x (ss.1 h))
      (fun x h => score x (ss.1 h))
    let win := fun x => if t ∈ D x then t else old x
    have co : Coherent X D win := by
      constructor
      · intro x h
        dsimp only [win]
        split
        · assumption
        · exact ho.mem x (mem_filter.mpr ⟨h,by assumption⟩)
      intro x h y h' p q
      by_cases a : t ∈ D x
      · have b : t ∈ D y := by simpa [win,a] using p
        simp [win,a,b]
      have b : t ∉ D y := fun b => a (by simpa [win,b] using q)
      simp only [win,ite_eq_right a,ite_eq_right b] at p q ⊢
      exact ho.agree x (mem_filter.mpr ⟨h,a⟩) y (mem_filter.mpr ⟨h',b⟩) p q
    refine ⟨win,co,?_⟩
    have rest : (∑ x ∈ R, award B P old x) = ∑ x ∈ R, award B P win x := by
      apply sum_congr rfl
      intro x h
      simp [award,win,(mem_filter.mp h).2]
    have done : (∑ x ∈ X with t ∈ B x, P) =
        ∑ x ∈ X with t ∈ D x, award B P win x := by
      rw [sum_filter,sum_filter]
      apply sum_congr rfl
      intro x h
      by_cases a : t ∈ D x
      · simp [a,award,win]
      have b : t ∉ B x := fun e => a (sub x h e)
      simp [a,b]
    rw [done] at pay
    rw [rest] at paid
    rw [← sum_filter_add_sum_filter_not X (fun x => t ∈ D x) c,
      ← sum_filter_add_sum_filter_not X (fun x => t ∈ D x) (award B P win)]
    exact Nat.add_le_add pay paid

theorem award_card (X : Finset α) (B : α → Finset β) (P : ℕ) (win : α → β) :
    (∑ x ∈ X, award B P win x) = P*(X.filter (fun x => win x ∈ B x)).card := by
  unfold award
  rw [← sum_filter]
  simp [Nat.mul_comm]

end Greedy.Rates
