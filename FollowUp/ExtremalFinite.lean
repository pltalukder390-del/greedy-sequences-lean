module

public import FollowUp.ExtremalTheorem
public import Mathlib.Data.Finset.Sort

/-!
# Finite subsets in ordinary increasing order

A rule is tested only on windows of actual members. Padding after the
last element lets us use the same function type for a finite competitor
and an infinite sequence.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Extremal
open Finset

variable {S : Finset ℤ} {a : ℕ → ℤ} {N i j : ℕ} {w : Window}

def enum (S : Finset ℤ) (N i : ℕ) : ℤ :=
  if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else N+((i:ℤ)-S.card)+1

def Satisfies (w : Window) (S : Finset ℤ) (N : ℕ) : Prop :=
  ∀ j, j+w.d < S.card → w.out (enum S N) j ∉ S

theorem enum_mem (N : ℕ) (lt : i < S.card) : enum S N i ∈ S := by
  rw [enum,dite_eq_left lt]
  exact S.orderEmbOfFin_mem _ _

theorem enum_high (N : ℕ) (le : S.card ≤ i) : (N:ℤ) < enum S N i := by
  rw [enum,dite_eq_right (by omega)]
  omega

theorem enum_iff (p : S ⊆ Ioc (0:ℤ) N) : enum S N i ≤ N ↔ i < S.card := by
  constructor
  · exact fun le => lt_of_not_ge (fun hi => (enum_high N hi).not_ge le)
  intro lt
  exact (mem_Ioc.mp (p (enum_mem _ lt))).2

theorem enum_ordered (p : S ⊆ Ioc (0:ℤ) N) : Ordered (enum S N) := by
  constructor
  · intro i
    rcases lt_or_ge i S.card with l|g
    · exact (mem_Ioc.mp (p (enum_mem N l))).1
    have := enum_high N g
    omega
  intro i j lt
  rcases lt_or_ge j S.card with l|g
  · rw [enum,dite_eq_left (lt.trans l),enum,dite_eq_left l]
    exact (S.orderEmbOfFin rfl).strictMono (show (⟨i,lt.trans l⟩ : Fin S.card) < ⟨j,l⟩ from lt)
  rcases lt_or_ge i S.card with v|t
  · exact ((enum_iff p).mpr v).trans_lt (enum_high N g)
  rw [enum,dite_eq_right (by omega),enum,dite_eq_right (by omega)]
  omega

theorem enum_rank (p : S ⊆ Ioc (0:ℤ) N) : rank (enum S N) N=S.card := by
  have step (n : ℕ) : n < rank (enum S N) N ↔ n < S.card :=
    (enum_ordered p).lt_rank.trans (enum_iff p)
  have := step S.card
  have := step (rank (enum S N) N)
  omega

theorem enum_terms (p : S ⊆ Ioc (0:ℤ) N) : terms (enum S N) N=S := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨⟨i,rfl⟩,le⟩ := (enum_ordered p).terms_mem.mp hz
    exact enum_mem _ ((enum_iff p).mp le)
  rw [(enum_ordered p).terms_card,enum_rank p]

theorem satisfies_iff (p : S ⊆ Ioc (0:ℤ) N) :
    Satisfies w S N ↔ Valid w (enum S N) N := by
  constructor
  · intro h
    refine ⟨enum_ordered p,?_⟩
    intro i j lo eq
    have v := w.later (enum_ordered p) j
    have hi := (enum_iff p).mp (show enum S N (j+w.d) ≤ N by omega)
    exact h j hi (eq.symm ▸ enum_mem N ((enum_iff p).mp lo))
  intro h j _ mem
  have mem' : w.out (enum S N) j ∈ terms (enum S N) N := by rwa [enum_terms p]
  obtain ⟨⟨i,e⟩,le⟩ := h.toOrdered.terms_mem.mp mem'
  exact h.avoid i j (e.trans_le le) e.symm

theorem terms_enum (h : Ordered a) (hi : i < rank a N) :
    enum (terms a N) N i=a i := by
  have r := h.terms_card N
  let f : Fin (rank a N) → ℤ := fun j => a j.val
  have mem (j : Fin (rank a N)) : f j ∈ terms a N :=
    h.terms_mem.mpr ⟨⟨j.val,rfl⟩,h.lt_rank.mp j.isLt⟩
  have inc : StrictMono f := fun _ _ lt => h.inc lt
  have eq := orderEmbOfFin_unique r mem inc
  have q := congrFun eq ⟨i,hi⟩
  rw [enum,dite_eq_left (by omega)]
  rw [orderEmbOfFin_apply] at q ⊢
  exact q.symm

theorem Valid.satisfies (p : Valid w a N) : Satisfies w (terms a N) N := by
  intro j hj mem
  rw [p.toOrdered.terms_card] at hj
  have v := enum_ordered (p.toOrdered.terms_sub N)
  have eq (k : ℕ) (le : k ≤ w.d) := terms_enum p.toOrdered (show j+k < rank a N by omega)
  have e : w.out (enum (terms a N) N) j=w.out a j :=
    le_antisymm (w.mono v p.toOrdered le_rfl (fun k l => (eq k l).le))
      (w.mono p.toOrdered v le_rfl (fun k l => (eq k l).ge))
  rw [e] at mem
  obtain ⟨⟨i,t⟩,le⟩ := p.toOrdered.terms_mem.mp mem
  exact p.avoid i j (t.trans_le le) t.symm

theorem finite_maximum (w : Window) (N : ℕ) :
    IsGreatest {m : ℕ | ∃ S : Finset ℤ, S ⊆ Ioc (0:ℤ) N ∧ Satisfies w S N ∧ S.card=m}
      (rank w.seq N) := by
  have h := w.complete.toOrdered
  refine ⟨⟨_,h.terms_sub N,(w.complete.valid N).satisfies,h.terms_card N⟩,?_⟩
  rintro _ ⟨S,p,q,rfl⟩
  have v := (optimal ((satisfies_iff p).mp q) w.complete le_rfl).1
  rwa [enum_rank p] at v

end Greedy.Extremal
