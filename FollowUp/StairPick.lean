module

public import FollowUp.StairFinite

/-!
# Finite tests and selection of the least admissible extension
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

def Ready (s : ℕ) (b : ℕ → ℕ) (n k r : ℕ) : Prop :=
  ∀ u < s, k+shift b r u ≤ n

instance (s : ℕ) (b : ℕ → ℕ) (n k r : ℕ) : Decidable (Ready s b n k r) := by
  unfold Ready
  infer_instance

def Clear (s : ℕ) (b a : ℕ → ℕ) (n x : ℕ) : Prop :=
  ∀ k < n+1, ∀ r < s, Ready s b n k r → row s b a k r ≠ x

instance (s : ℕ) (b a : ℕ → ℕ) (n x : ℕ) : Decidable (Clear s b a n x) := by
  unfold Clear
  infer_instance

def Next (s : ℕ) (b a : ℕ → ℕ) (n x : ℕ) : Prop :=
  a n < x ∧ Clear s b a n x

instance (s : ℕ) (b a : ℕ → ℕ) (n x : ℕ) : Decidable (Next s b a n x) := by
  unfold Next
  infer_instance

def Least (s : ℕ) (b a : ℕ → ℕ) (n x : ℕ) : Prop :=
  Next s b a n x ∧ ∀ y, Next s b a n y → x ≤ y

variable {a b f : ℕ → ℕ} {s n x k r : ℕ}

theorem Ready.same (h : Ready s b n k r) (e : ∀ i ≤ n, a i = f i) :
    row s b a k r = row s b f k r := by
  rw [row_sum,row_sum]
  exact sum_congr rfl fun u m => e _ (h _ (mem_range.mp m))

theorem Next.transfer (t : Next s b a n x) (e : ∀ i ≤ n, a i = f i) :
    Next s b f n x := by
  refine ⟨by rw [← e n le_rfl]; exact t.1,?_⟩
  intro k l r v u
  rw [← u.same e]
  exact t.2 k l r v u

theorem choice_exists (s : ℕ) (b a : ℕ → ℕ) (n : ℕ) : ∃ x, Next s b a n x := by
  let T := ∑ k ∈ range (n+1), ∑ r ∈ range s, row s b a k r
  refine ⟨a n+T+1,by omega,?_⟩
  intro k l r e _
  have g : row s b a k r ≤ T := by
    apply le_trans (b := ∑ j ∈ range s, row s b a k j)
    · exact single_le_sum (f := row s b a k) (fun _ _ => Nat.zero_le _) (mem_range.mpr e)
    exact single_le_sum (f := fun i => ∑ j ∈ range s, row s b a i j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr l)
  omega

def pick (s : ℕ) (b a : ℕ → ℕ) (n : ℕ) : ℕ := Nat.find (choice_exists s b a n)

theorem pick_spec (s : ℕ) (b a : ℕ → ℕ) (n : ℕ) : Least s b a n (pick s b a n) :=
  ⟨Nat.find_spec (choice_exists s b a n),fun _ h => Nat.find_min' (choice_exists s b a n) h⟩

end Greedy.Stair
