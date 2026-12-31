module

public import FollowUp.StairCutoff

/-!
# A finite test for bounded gaps and automaticity
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def critical (s d : ℕ) := s*d/(s-1)+2

def cap (a : ℕ → ℕ) (s d c : ℕ) := max (a (c+1)) (critical s d)

def pass (a : ℕ → ℕ) (s d c : ℕ) : Bool :=
  let B := cap a s d c
  (List.range (cutoff s d c B)).all (fun i => decide (gap a i ≤ B))

variable {s d c B G : ℕ} {a b : ℕ → ℕ}

theorem critical_iff (sz : 2 ≤ s) :
    G ≤ critical s d ↔ (s-1)*G ≤ s*d+2*(s-1) := by
  have p : 0 < s-1 := by omega
  have h : G-2 ≤ s*d/(s-1) ↔ (G-2)*(s-1) ≤ s*d := Nat.le_div_iff_mul_le p
  rw [mul_comm (G-2),Nat.mul_sub,Nat.sub_le_iff_le_add,Nat.sub_le_iff_le_add,
    mul_comm (s-1) 2] at h
  exact h

theorem Run.bounded_iff (h : Run s d c b a) :
    Bounded a ↔ ∀ i, c < a i → gap a i ≤ critical s d := by
  simp only [h.bound_iff,critical_iff h.size]

theorem Run.capped (h : Run s d c b a) (u : Bounded a) (i : ℕ) :
    gap a i ≤ cap a s d c := by
  rcases lt_or_ge c (a i) with l|l
  · exact le_max_of_le_right (h.bounded_iff.mp u i l)
  have := start_le h.inc i
  exact le_max_of_le_left ((Nat.sub_le _ _).trans (h.inc.monotone (by omega)))

theorem Run.universal_test (h : Run s d c b a) (B : ℕ) :
    (∀ i, gap a i ≤ B) ↔ ∀ i < cutoff s d c B, gap a i ≤ B := by
  refine ⟨fun t i _ => t i,?_⟩
  intro u i
  by_contra! l
  have e : ∃ j, B < gap a j := ⟨i,l⟩
  have f : FirstLarge a B (Nat.find e) :=
    ⟨Nat.find_spec e,fun _ g => le_of_not_gt (Nat.find_min e g)⟩
  exact f.1.not_ge (u _ (h.locate_first f))

theorem Run.finite_test (h : Run s d c b a) :
    Bounded a ↔ pass a s d c = true := by
  have g : Bounded a ↔ ∀ i, gap a i ≤ cap a s d c :=
    ⟨h.capped,fun t => ⟨_,t⟩⟩
  simp only [g,h.universal_test (cap a s d c),pass,List.all_eq_true,List.mem_range,
    decide_eq_true_eq]

theorem Run.some_base (h : Run s d c b a) :
    (∃ q, Automatic q (Hit a)) ↔ pass a s d c = true := by
  rw [← h.finite_test]
  exact ⟨fun ⟨_,t⟩ => h.quadratic.automatic_bounded h.inc t,fun t => ⟨_,h.automatic t⟩⟩

end Greedy.Stair
