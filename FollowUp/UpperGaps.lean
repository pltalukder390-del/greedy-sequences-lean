module

public import FollowUp.UpperSites

/-!
# Two restrictions on the gaps witnessing a pair sum
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

def delta (a b : ℕ) := (a-b)+(b-a)

variable {A : Finset ℕ} {l h i j x : ℕ}

theorem Next.order (p : Next A l h) (q : Next A i j) (d : l+h < i+j) : h ≤ i := by
  have hl := p.lt
  have hi := q.lt
  have a := p.clear i q.left
  have b := q.clear h p.right
  have c := q.clear l p.left
  have e := p.clear j q.right
  omega

theorem Next.separated (p : Next A l h) (q : Next A i j) (d : l+h ≠ i+j) :
    h-l < delta (l+h) (i+j) := by
  have hl := p.lt
  have hi := q.lt
  rw [delta]
  rcases lt_or_gt_of_ne d with u|u
  · have := p.order q u
    omega
  · have := q.order p u
    omega

theorem Next.midpoint (p : Next A l h) (a : x ∈ A) :
    h-l ≤ delta (l+h) (2*x) := by
  have := p.clear x a
  have := p.lt
  rw [delta]
  omega

/-- Allowed positive gaps up to and including the given limit. -/
def gaps (s bound : ℕ) : List ℕ :=
  (List.range (bound+1)).filter (fun d => decide (0 < d ∧ d ≤ s ∧ (s+d)%2 = 0))

theorem mem_gaps {s b d : ℕ} : d ∈ gaps s b ↔
    0 < d ∧ d ≤ s ∧ (s+d)%2 = 0 ∧ d ≤ b := by
  simp only [gaps,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

def Realizes (A : Finset ℕ) (v s d : ℕ) : Prop :=
  Next A (v+(s-d)/2) (v+(s+d)/2)

theorem Next.realize {v s b : ℕ} (p : Next A l h) (e : l+h=2*v+s)
    (d : h-l ≤ b) (m : b ≤ s) :
    ∃ g ∈ gaps s b, Realizes A v s g := by
  have lt := p.lt
  refine ⟨h-l,mem_gaps.mpr (by omega),?_⟩
  unfold Realizes
  rw [show v+(s-(h-l))/2=l by omega,show v+(s+(h-l))/2=h by omega]
  exact p

theorem Forced.member {v s i : ℕ} (p : Forced A (2*v+s)) (a : v+i ∈ A)
    (m : delta s (2*i) ≤ s) :
    ∃ g ∈ gaps s (delta s (2*i)), Realizes A v s g := by
  obtain ⟨l,h,q,e⟩ := p
  apply q.realize e _ m
  have mid := q.midpoint a
  rw [delta] at mid ⊢
  omega

theorem Forced.neighbor {v s t : ℕ} (p : Forced A (2*v+s)) (q : Forced A (2*v+t))
    (n : s ≠ t) (m : delta s t - 1 ≤ s) :
    ∃ g ∈ gaps s (delta s t - 1), Realizes A v s g := by
  obtain ⟨l,h,u,e⟩ := p
  obtain ⟨a,b,w,f⟩ := q
  apply u.realize e _ m
  have near := u.separated w (by omega)
  rw [delta] at near ⊢
  omega

end Greedy.Upper
