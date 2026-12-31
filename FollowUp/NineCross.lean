module

public import FollowUp.NinePositive

/-!
# At most two positive windows matter for any of the three children
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

namespace Trace
variable {p : Spec} {s : ℕ → Cell} {n j i : ℕ}

theorem nearby (h : Trace p s) (l : term s i≤n) (u : n<term s (i+1)) (w : j<3) :
    (∃ k, p.first.value (listOf s) k=↑(3*n+j)) ↔
    p.first.value (listOf s) i=↑(3*n+j) ∨ (p.pos=.allThree ∧
      ∃ k, k+1=i ∧ p.first.value (listOf s) k=↑(3*n+j)) := by
  constructor
  · rintro ⟨k,e⟩
    obtain ⟨a,b⟩ := h.straddle w e
    have t := h.order.lt_iff_lt.mp (lt_of_le_of_lt a u)
    have v := h.order.lt_iff_lt.mp (lt_of_le_of_lt l b)
    by_cases z : k=i
    · exact .inl (z ▸ e)
    have eq : p.pos=.allThree := by
      cases f : p.pos <;> first | rfl | simp [Spec.first,f,two] at v; omega
    simp only [Spec.first,eq,three] at v
    exact .inr ⟨eq,k,by omega,e⟩
  rintro (e|⟨_,k,_,e⟩)
  · exact ⟨_,e⟩
  exact ⟨_,e⟩

theorem left_distance (h : Trace p s) (l : term s i≤n) (u : n<term s (i+1)) :
    (if (s n).take then 0 else (s n).age)=n-term s i ∧
    (p.pos=.allThree → (s n).gapOut=(s (term s i)).age) := by
  unfold Cell.gapOut
  by_cases t : (s n).take=true
  · have e := (h.at_cut l u).2.1.mp t
    simp [t,e]
  have b := h.at_right (lt_of_le_of_ne l (mt (h.at_cut l u).2.1.mpr t)) u.le
  simp only [ite_eq_right t]
  exact ⟨b.1,fun g => b.2 (by simp [Spec.prev,g])⟩

theorem earlier_eq (h : Trace p s) (l : term s i≤n) (u : n<term s (i+1)) (j : ℕ)
    (q : p.pos=.allThree) :
    ((s n).gapOut≠0 ∧ j+2*(n-term s i)+(s n).gapOut=(s n).right) ↔
    ∃ k, k+1=i ∧ p.first.value (listOf s) k=↑(3*n+j) := by
  have r := (h.at_cut l u).1
  rw [(h.left_distance l u).2 q]
  cases i with
  | zero => simp [term,h.age_one]
  | succ k =>
    have v := h.order (lt_add_one k)
    rw [h.age_term]
    simp only [Nat.succ.injEq,exists_eq_left,Form.value,Spec.first,q,trial3,listOf]
    simp only [three]
    change n+(s n).right=term s (k+2) at r
    omega

end Trace

namespace Trace
variable {p : Spec} {s : ℕ → Cell} {n j i : ℕ}

theorem cross_at (h : Trace p s) (l : term s i≤n) (u : n<term s (i+1)) (w : j<3) :
    (s n).cross p j ↔ ∃ k, p.first.value (listOf s) k=↑(3*n+j) := by
  obtain ⟨r,_,t⟩ := h.at_cut l u
  have a : (s n).take=true ∨ (s n).age≠0 := by
    by_contra! f
    have := h.never_zero n (Bool.eq_false_iff.mpr f.1) f.2
    have := h.pos i
    omega
  dsimp only [Cell.cross]
  rw [h.nearby l u w,and_iff_right a,(h.left_distance l u).1]
  cases q : p.pos with
  | oneTwo | twoOne =>
    simp only [Form.value,Spec.first,q,trial2,listOf]
    simp [two]
    omega
  | allThree =>
    have eq : term s (i+2)=term s (i+1)+(s n).jump := by
      rw [t q]; exact term.eq_2 _ (i+1)
    simp only [true_and,h.earlier_eq l u j q]
    apply or_congr_left
    simp only [Form.value,Spec.first,q,trial3,listOf]
    simp only [three]
    omega

theorem cross_eq (h : Trace p s) (n : ℕ) (w : j<3) :
    (s n).cross p j ↔ ∃ k, p.first.value (listOf s) k=↑(3*n+j) := by
  rcases Nat.eq_zero_or_pos n with rfl|l
  · constructor
    · rintro ⟨t,_⟩
      simp [h.start.1,h.start.2.1] at t
    rintro ⟨k,e⟩
    have := h.pos k
    have := (h.straddle w e).1
    omega
  obtain ⟨i,t,v⟩ := h.cover l
  exact h.cross_at t v w

end Trace

end Greedy.Ternary
