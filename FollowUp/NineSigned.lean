module

public import FollowUp.NineMemory
public import FollowUp.NinePrior

/-!
# The signed rule, including exclusions from every completed earlier window
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

namespace Trace
variable {p : Spec} {s : ℕ → Cell} {n i k m : ℕ}

/-- Every pending exclusion at n and only those exclusions come from a window
whose last entry is strictly before the trial. -/
theorem previously (h : Trace p s) (b : Prior s m n) :
    (s n).todo.testBit 0=true ↔ ∃ j, j+p.second.d<m ∧ p.second.value (listOf s) j=n := by
  rw [h.pending]
  constructor
  · rintro ⟨y,l,t,a,e⟩
    obtain ⟨i,rfl⟩ := h.image.mp t
    have w := (h.active (h.prior_term i)).mp a
    have u := (b.below i).mp l
    refine ⟨i-p.second.d,by omega,?_⟩
    rw [h.value_signed,Nat.sub_add_cancel w]
    simpa using e
  rintro ⟨j,w,u⟩
  rw [h.value_signed] at u
  exact ⟨_,(b.below _).mpr w,h.taken _,
    (h.active (h.prior_term _)).mpr (Nat.le_add_left _ _),by simpa using u⟩

theorem collision (h : Trace p s) (b : Prior s m n) (a : (s n).active p) :
    (0<(s n).back p ∧ (s n).past.testBit (((s n).back p).toNat-1)=true) ↔
    ∃ i<m, (n:ℤ)-(s n).back p=listOf s i := by
  constructor
  · rintro ⟨u,z⟩
    obtain ⟨y,l,t,e⟩ := (h.old a u).mp z
    obtain ⟨i,rfl⟩ := h.image.mp t
    exact ⟨i,(b.below _).mp l,e.symm⟩
  rintro ⟨i,w,e⟩
  have v := (b.below i).mpr w
  unfold listOf at e
  have z : 0<(s n).back p := by omega
  exact ⟨z,(h.old a z).mpr ⟨_,v,h.taken _,e.symm⟩⟩

theorem signed (h : Trace p s) (b : Prior s m n) :
    (s n).denied p=false ↔ Allowed p.second (listOf s) m n := by
  rw [Bool.eq_false_iff,Ne]
  simp only [Cell.denied,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,h.previously b]
  constructor
  · intro f k e
    have a := (h.active b).mpr (by omega)
    refine ⟨fun j u w => f (.inl ⟨j,by omega,w⟩),?_,?_⟩
    · rw [h.trial_signed b e]
      exact fun t => f (.inr ⟨a,.inl (by omega)⟩)
    intro j l
    rw [h.trial_signed b e]
    exact fun t => f (.inr ⟨a,.inr ((h.collision b a).mpr ⟨j,by omega,t⟩)⟩)
  rintro ok (⟨j,l,w⟩|⟨a,f⟩)
  · exact (ok (m-p.second.d) (by omega)).1 j (by omega) w
  have w := (h.active b).mp a
  have e := Nat.sub_add_cancel w
  obtain ⟨_,u,v⟩ := ok _ e
  rw [h.trial_signed b e] at u v
  rcases f with g|g
  · exact u (by omega)
  obtain ⟨j,l,t⟩ := (h.collision b a).mp g
  exact v j (by omega) t

end Trace

end Greedy.Ternary
