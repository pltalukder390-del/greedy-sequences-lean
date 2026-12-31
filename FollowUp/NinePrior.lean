module

public import FollowUp.NineHistory

/-!
# The number of terms strictly before the current integer
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

/-- There are exactly m selected terms strictly below n. -/
structure Prior (s : ℕ → Cell) (m n : ℕ) : Prop where
  pos : 0<n
  below : ∀ i, term s i<n ↔ i<m

namespace Trace
variable {p : Spec} {s : ℕ → Cell} {n i k m : ℕ}

theorem prior_term (h : Trace p s) (i : ℕ) : Prior s i (term s i) :=
  ⟨h.pos i,fun _ => h.order.lt_iff_lt⟩

theorem prior_between (h : Trace p s) (l : term s i<n) (u : n≤term s (i+1)) :
    Prior s (i+1) n := by
  refine ⟨lt_trans (h.pos i) l,fun j => ⟨fun t => h.order.lt_iff_lt.mp (lt_of_lt_of_le t u),?_⟩⟩
  exact fun t => lt_of_le_of_lt (h.order.monotone (show j≤i by omega)) l

theorem at_prior (h : Trace p s) (b : Prior s (i+1) n) :
    (s n).age=n-term s i ∧ (p.prev=true → (s n).gap=(s (term s i)).age) :=
  h.at_right ((b.below _).mpr (lt_add_one i))
    (le_of_not_gt (mt (b.below _).mp (lt_irrefl _)))

theorem age_positive (h : Trace p s) (b : Prior s m n) :
    (s n).age≠0 ↔ 0<m := by
  cases m with
  | zero =>
    have z := b.pos
    have w : ¬term s 0<n := mt (b.below _).mp (lt_irrefl _)
    rw [term] at w
    rw [show n=1 by omega,h.age_one]
    simp
  | succ i =>
    have := (h.at_prior b).1
    have l := (b.below i).mpr (lt_add_one i)
    omega

theorem active (h : Trace p s) (b : Prior s m n) :
    (s n).active p ↔ p.second.d≤m := by
  unfold Cell.active
  rw [h.age_positive b]
  by_cases c : p.c=0
  · simp [Spec.second,c,two]
    omega
  have req : p.prev=true := by simp [Spec.prev,c]
  cases m with
  | zero => simp [Spec.second,c,three]
  | succ i =>
    rw [(h.at_prior b).2 req,h.age_positive (h.prior_term i)]
    simp only [Spec.second,ite_eq_right c,three]
    omega

theorem trial_signed (h : Trace p s) (b : Prior s m n) (e : k+p.second.d=m) :
    p.second.trial (listOf s) k n = (n:ℤ)-(s n).back p := by
  subst m
  by_cases c : p.c=0
  · simp only [Spec.second,c,ite_true] at b ⊢
    change Prior s (k+1) n at b
    have l := (b.below k).mpr (lt_add_one k)
    rw [trial2,Cell.back,c,(h.at_prior b).1,Int.ofNat_sub l.le]
    unfold listOf
    ring
  have req : p.prev=true := by simp [Spec.prev,c]
  simp only [Spec.second,ite_eq_right c] at b ⊢
  change Prior s (k+1+1) n at b
  have l := (b.below (k+1)).mpr (lt_add_one _)
  obtain ⟨a,g⟩ := h.at_prior b
  rw [trial3,Cell.back,a,g req,h.age_term,Int.ofNat_sub l.le,
    Int.ofNat_sub (h.order (lt_add_one k)).le]
  unfold listOf
  ring

theorem value_signed (h : Trace p s) (k : ℕ) :
    p.second.value (listOf s) k = (term s (k+p.second.d):ℤ)-
      (s (term s (k+p.second.d))).back p :=
  h.trial_signed (h.prior_term _) rfl

end Trace

end Greedy.Ternary
