module

public import FollowUp.PhaseResidual

/-!
# All possible values of the normalized error
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

def possible (L : ℕ) (z : ℤ) : Prop :=
  z=0 ∨ z=1 ∨ z=3 ∨ z=4 ∨ (z=2 ∧ L=5)

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}

theorem zero_value (L : ℕ) (a : ℕ → ℤ) : remainder L a 0=0 := by
  simp [remainder,below,countTerms]

theorem rule_range (L i : ℕ) (v : ℤ) : possible L (rule L i v) := by
  unfold rule possible
  split
  · omega
  split <;> omega

variable (r : Run (P L h) Q a)
include r

theorem only_values (n : ℕ) : possible L (remainder L a n) := by
  by_cases low : n≤1
  · rcases (show n=0 ∨ n=1 by omega) with e|e
    · rw [e,zero_value]
      exact Or.inl rfl
    rw [e,remainder_one r]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨i,u,v⟩ := r.bracket (x:=(n:ℤ)-1) (by omega)
  rw [exact_remainder r (i:=i) (by omega) (by omega)]
  exact rule_range _ _ _

theorem sharp_bound (n : ℕ) :
    0≤2*disc L a (10*L*n)-3*disc L a n ∧
    2*disc L a (10*L*n)-3*disc L a n≤4*(100*(L:ℤ)-15) := by
  rw [cleared]
  have v := only_values r n
  unfold possible at v
  have w : 0≤(100*(L:ℤ)-15) := by omega
  exact ⟨mul_nonneg w (by omega),by
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by omega) w⟩

theorem five (par : i%2=0) :
    ∃ j, j%2=(i/2+1)%2 ∧ a j=mark L a i-4 ∧ a (j+1)=mark L a i+1 := by
  obtain ⟨_,e,f⟩ := arrive r i
  rw [ite_eq_left par] at e
  have t := (even_word r par).2.2
  rw [evenWord,Trace,Trace] at t
  have u : a (entry L a i+1)=a (entry L a i)+1 := t.1
  have v : a (entry L a i+1+1)=a (entry L a i+1)+5 := t.2.1
  exact ⟨entry L a i+1,by omega,by omega,by omega⟩

theorem mark_values (par : i%2=0) :
    (∃ n : ℕ, (n:ℤ)=mark L a i-3 ∧ remainder L a n=1-↑((i/2+1)%2:ℕ)) ∧
    (∃ n : ℕ, (n:ℤ)=mark L a i+1 ∧ remainder L a n=3+↑((i/2+1)%2:ℕ)) ∧
    (L=5 → (i/2+1)%2=1 → ∃ n : ℕ, (n:ℤ)=mark L a i-1 ∧ remainder L a n=2) := by
  obtain ⟨j,p,e,f⟩ := five r par
  have := r.pos j
  have get (z : ℤ) (low : -4<z) (hi : z≤1) :
      ∃ n : ℕ, (n:ℤ)=mark L a i+z ∧ remainder L a n=rule L j (2*z+3) := by
    refine ⟨(mark L a i+z).toNat,by omega,?_⟩
    rw [exact_remainder r (i:=j) (by omega) (by omega)]
    exact congrArg (rule L j) (by unfold mid; omega)
  obtain ⟨n,x,y⟩ := get (-3) (by decide) (by decide)
  obtain ⟨m,v,w⟩ := get 1 (by decide) (by decide)
  have l : rule L j (2*(-3)+3)=1-↑((i/2+1)%2:ℕ) := by
    unfold rule
    rw [ite_eq_left (by decide),p]
  have t : rule L j (2*1+3)=3+↑((i/2+1)%2:ℕ) := by
    simp [rule,p]
  refine ⟨⟨n,by omega,y.trans l⟩,⟨m,v,w.trans t⟩,?_⟩
  intro hl he
  obtain ⟨k,u,z⟩ := get (-1) (by decide) (by decide)
  refine ⟨k,by omega,?_⟩
  rw [z]
  simp [rule,p,he,hl]

end Greedy.Switch.Phase
