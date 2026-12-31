module

public import FollowUp.DefectActual

/-!
# A parametrized input that realizes a maximal interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

def pivot (n : ℕ) := 2*period n - 5
def center (n : ℕ) := ((n:ℤ)+2)*pivot n
def base (n : ℕ) := period n*pivot n

def leftA (n : ℕ) : ℤ := if n%3=2 then 5 else 3
def leftB (n : ℕ) : ℤ := if n%3=0 then 1 else 2

def target (n i : ℕ) : ℤ :=
  let k := n/3
  if i < 4 then pivot n-1+i
  else if i = 4 then center n-k-leftA n
  else if i = 5 then center n-k-leftB n
  else center n-k+(i:ℤ)-6+(if k+5 ≤ i then 1 else 0)

variable {n : ℕ}

theorem base_eq (n : ℕ) : base n = 3*center n := by
  unfold base center
  rw [period_mul]
  ring

theorem headroom (h : 6 ≤ n) : pivot n+(n/3:ℕ)+8 < center n := by
  have big : ((n/3:ℕ):ℤ)+8 < pivot n := by unfold pivot period; omega
  have t := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ (n:ℤ)+2 by omega)
    (show 0 ≤ pivot n by omega)
  unfold center
  omega

theorem target_inc (h : 6 ≤ n) : StrictMono (target n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have d := headroom h
  have p : 1 ≤ leftB n ∧ leftB n < leftA n ∧ leftA n ≤ 5 := by
    unfold leftB leftA
    split_ifs <;> omega
  simp only [target]
  split_ifs <;> omega

theorem cluster_pair (a : ℕ → ℤ) (i : ℕ) :
    Fast a (2*a (i+1)+a (i+2)) ∧ Fast a (a i+2*a (i+2)) :=
  ⟨⟨i+1,Or.inl rfl⟩,⟨i+1,Or.inr ⟨i,rfl,rfl⟩⟩⟩

theorem two_left (h : 6 ≤ n) :
    Fast (target n) (base n-n-3) ∧ Fast (target n) (base n-n-2) := by
  obtain ⟨u,v⟩ := cluster_pair (target n) 4
  have b : ¬ n/3+5 ≤ 6 := by omega
  norm_num [target,b] at u v
  rw [base_eq]
  unfold leftA at v
  unfold leftB at u
  split_ifs at u v <;> constructor <;> first
    | convert u using 1; omega
    | convert v using 1; omega

theorem two_right (h : 6 ≤ n) :
    Fast (target n) (base n) ∧ Fast (target n) (base n+1) := by
  obtain ⟨u,v⟩ := cluster_pair (target n) (n/3+4)
  rw [base_eq]
  simp only [target] at u v
  split_ifs at u v <;> try omega
  constructor
  all_goals first | convert u using 1; omega | convert v using 1; omega

theorem tail_special (n : ℕ) : Output (special n) (target n) (base n+2) := by
  refine ⟨2,?_⟩
  rw [special,two_value]
  norm_num [target,base,pivot,period]
  ring

theorem center_block (n : ℕ) :
    Covered (family n) (target n) (base n-((n:ℤ)+1)) (base n) := by
  have e : target n 1 = pivot n := by norm_num [target]
  have u : target n (0+1) = target n 0 + 1 := by norm_num [target]
  have g := unit_block n u
  change Covered _ _ (period n*target n 1-_) (period n*target n 1) at g
  rw [e] at g
  exact g

end Greedy.Defect
