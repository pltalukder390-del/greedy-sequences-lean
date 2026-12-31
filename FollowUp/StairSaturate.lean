module

public import FollowUp.StairSharp

/-!
# Stopping when a full band of centers repeats
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d c B X T p i : ℕ} {a b : ℕ → ℕ}

/-- A full band of centers in which no new state is first seen. -/
def Repeated (a : ℕ → ℕ) (s R T : ℕ) : Prop :=
  ∀ n, T ≤ n → n < s*T → ¬New (key a R) n

theorem Run.no_new (h : Run s d c b a) (z : Zone a B X) (pos : 0 < T)
    (rep : Repeated a s (radius d c B) T) (p : ℕ) (l : T ≤ p)
    (u : p+radius d c B ≤ X) : ¬New (key a (radius d c B)) p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rcases lt_or_ge p (s*T) with small|big
    · exact rep p l small
    have lt := Nat.div_lt_self (show 0 < p by omega) h.size
    have low : T ≤ p/s := (Nat.le_div_iff_mul_le h.toShape.pos).mpr (by rwa [mul_comm])
    exact fun e => ih _ lt low (by omega) (h.parent_new z e u)

theorem Run.band_test (h : Run s d c b a) (pos : 0 < T)
    (rep : Repeated a s (radius d c B) T) :
    (∀ j, gap a j ≤ B) ↔ ∀ j, a j+B < s*T+radius d c B → gap a j ≤ B := by
  refine ⟨fun t j _ => t j,?_⟩
  intro t j
  by_contra! l
  have e : ∃ i, B < gap a i := ⟨j,l⟩
  let i := Nat.find e
  have f : FirstLarge a B i := ⟨Nat.find_spec e,fun _ g => le_of_not_gt (Nat.find_min e g)⟩
  have far := le_of_not_gt (fun g => f.1.not_ge (t i g))
  let R := radius d c B
  have r : B ≤ R := by
    have := Nat.le_mul_of_pos_left B (show 0 < d+1 by omega)
    unfold R radius
    omega
  have st := Nat.le_mul_of_pos_left T h.toShape.pos
  have eq : a i+B-R+R = a i+B := by unfold R; omega
  exact h.no_new (f.zone h.inc) pos rep (a i+B-R) (by unfold R; omega)
    eq.le (f.new h.inc r eq)

theorem eventually_old {α : Type} [Fintype α] (f : ℕ → α) :
    ∃ T : ℕ, 0 < T ∧ ∀ n ≥ T, ¬New f n := by
  classical
  let rep (x : α) : ℕ := if u : ∃ n, f n = x then u.choose else 0
  refine ⟨univ.sup rep + 1,by omega,?_⟩
  intro n l e
  have lt := le_sup (f := rep) (mem_univ (f n))
  apply e (rep (f n)) (by omega)
  have u : ∃ m, f m = f n := ⟨n,rfl⟩
  simp only [rep,dite_eq_left u]
  exact u.choose_spec

theorem Run.band_iff (h : Run s d c b a) (B : ℕ) :
    (∀ j, gap a j ≤ B) ↔
      ∃ T, 0 < T ∧ Repeated a s (radius d c B) T ∧
        ∀ j, a j+B < s*T+radius d c B → gap a j ≤ B := by
  constructor
  · intro g
    obtain ⟨T,p,v⟩ := eventually_old (key a (radius d c B))
    exact ⟨T,p,fun n l _ => v n l,fun j _ => g j⟩
  rintro ⟨T,p,v,u⟩
  exact (h.band_test p v).mpr u

end Greedy.Stair
