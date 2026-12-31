module

public import FollowUp.NineScan

/-!
# The binary pair (1,1) and (4,-3) of Observation 7.8
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

/-- Positive pair of sum two. -/
def plus : Form := two 1 1 (by decide)

/-- Only the signed component and gap field of the record specification
are used. The dilation and positive component are different in this problem. -/
def cfg : Spec := ⟨.oneTwo,0,4,17,by decide⟩

def backward : Form := two 4 (-3) (by decide)
theorem eq_signed : cfg.second=backward := rfl

def Solves := ∃! a, Run plus backward a

def Sharp (a : ℕ → ℤ) := (∀ i, a (i+1)-a i≤17) ∧ ∃ i, a (i+1)-a i=17

def pairHit (x : Cell) (j : ℕ) : Prop :=
  (x.take=true ∨ x.age≠0) ∧ j+(if x.take then 0 else x.age)=x.right

namespace Proof
variable {s : ℕ → Cell} {n m i j : ℕ}

theorem plus_ok (h : Trace cfg s) (b : Prior s m n) :
    Allowed plus (listOf s) m n ↔ ¬∃ k, term s k+term s (k+1)=n := by
  constructor
  · rintro u ⟨k,e⟩
    have w := h.pos k
    have l := (b.below (k+1)).mp (by omega)
    have v := (u (m-1) (show m-1+1=m by omega)).1 k (by omega)
    simp only [plus,Form.value,trial2,listOf,one_mul] at v
    exact v (by exact_mod_cast e)
  intro f k w
  change k+1=m at w
  refine ⟨?_,?_,?_⟩
  · intro t _ e
    simp only [plus,Form.value,trial2,listOf,one_mul] at e
    exact f ⟨t,by exact_mod_cast e⟩
  · have := h.pos k
    simp only [plus,trial2,listOf,one_mul]
    omega
  intro i u
  change i<k+1 at u
  have l := (b.below i).mpr (by omega)
  have := h.pos k
  simp only [plus,trial2,listOf,one_mul]
  omega

theorem pair_eq (h : Trace cfg s) (n : ℕ) (w : j<2) :
    pairHit (s n) j ↔ ∃ k, term s k+term s (k+1)=2*n+j := by
  rcases Nat.eq_zero_or_pos n with rfl|l
  · constructor
    · rintro ⟨t,_⟩
      simp [h.start.1,h.start.2.1] at t
    rintro ⟨k,e⟩
    have := h.pos k
    have := h.order (lt_add_one k)
    omega
  obtain ⟨i,a,b⟩ := h.cover l
  have r := (h.at_cut a b).1
  have z : (s n).take=true ∨ (s n).age≠0 := by
    by_contra! f
    exact l.ne' (h.never_zero _ (Bool.eq_false_iff.mpr f.1) f.2)
  rw [pairHit,and_iff_right z,(h.left_distance a b).1]
  constructor
  · exact fun _ => ⟨i,by omega⟩
  rintro ⟨k,e⟩
  have t := h.order (lt_add_one k)
  have v := h.order.lt_iff_lt.mp (show term s i<term s (k+1) by omega)
  have u := h.order.lt_iff_lt.mp (show term s k<term s (i+1) by omega)
  rw [show i=k by omega] at a b r ⊢
  omega

def BinaryLaw (s : ℕ → Cell) := ∀ n j, j<2 → 0<2*n+j →
  ((s (2*n+j)).take=true ↔ ¬pairHit (s n) j ∧ (s (2*n+j)).denied cfg=false)

theorem run (h : Trace cfg s) (law : BinaryLaw s) : Run plus backward (listOf s) := by
  apply h.toRun
  intro m n b
  have t : 0<2*(n/2)+n%2 := by rw [Nat.div_add_mod]; exact b.pos
  have r := law _ _ (Nat.mod_lt n (by decide : 0<2)) t
  rw [pair_eq h _ (Nat.mod_lt _ (by decide)),Nat.div_add_mod] at r
  rw [plus_ok h b,←eq_signed,←h.signed b]
  exact r

end Proof

end Greedy.DyadicPair
