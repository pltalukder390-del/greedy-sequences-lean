module

public import FollowUp.State

/-!
# Arithmetic progressions reaching all 3m+1 states

The prefixes 100i+17, 100i+1 and 100i+16 realize all three tags.
Multiplication by 100 permutes the residues modulo m.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Decimal
open Several

variable {m : ℕ} {a : ℕ → ℤ}

theorem prime_to_ten (hm : m%10 = 3) : m.Coprime 10 := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,hm]
  decide

theorem prime_to_hundred (hm : m%10 = 3) : m.Coprime 100 :=
  (prime_to_ten hm).pow_right 2

theorem affine_residue {b : ℕ} (p : 0 < m) (co : m.Coprime b) (d : ℕ) (r : Fin m) :
    ∃ i : Fin m, (b*i.val+d)%m = r.val := by
  let f (i : Fin m) : Fin m := ⟨(b*i.val+d)%m,Nat.mod_lt _ p⟩
  have inj : Function.Injective f := by
    intro i j equal
    have eq : b*i.val+d ≡ b*j.val+d [MOD m] := congrArg Fin.val equal
    have e : i.val ≡ j.val [MOD m] :=
      Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_right_cancel (Nat.ModEq.refl d) eq)
    exact Fin.ext (e.eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj r
  exact ⟨i,congrArg Fin.val hi⟩

theorem missing17 (hm : m%10 = 3) (h : Process m a) (i : ℕ) :
    ¬ Occurs a ↑(100*i+17) := by
  push_cast
  exact h.omit forwardF (first_stream hm h i).1

theorem tag17 (hm : m%10 = 3) (h : Process m a) (i : ℕ) :
    tag a m (100*i+17) = 0 := by
  unfold tag
  rw [ite_eq_right (missing17 hm h i)]

theorem tag1 (hm : m%10 = 3) (h : Process m a) (i : ℕ) :
    tag a m (100*i+1) = 1 := by
  have d : Duo a ↑(100*i+1) := by
    apply duo (by omega) h <;> try unfold End
    all_goals omega
  have c : Closed a m (100*i+1) := Or.inl d
  unfold tag
  rw [ite_eq_left d.1,ite_eq_left c]

theorem tag16 (hm : m%10 = 3) (h : Process m a) (i : ℕ) :
    tag a m (100*i+16) = 2 := by
  have yes : Occurs a ↑(100*i+16) := hit (by omega) h (by omega) (by unfold End; omega)
  have c : ¬ Closed a m (100*i+16) := by
    rintro (d|⟨x,_,e⟩)
    · apply missing17 hm h i
      rw [show ((100*i+17:ℕ):ℤ) = ↑(100*i+16)+1 by omega]
      exact d.2
    omega
  unfold tag
  rw [ite_eq_left yes,ite_eq_right c]

theorem accessible (hm : m%10 = 3) (h : Process m a) (p : 0 < m) :
    Function.Surjective (state p a) := by
  rintro (_|⟨r,c⟩)
  · exact ⟨0,by simp [state]⟩
  have words (d : ℕ) (hd : 0 < d) (tags : ∀ i, tag a m (100*i+d) = c) :
      ∃ n, state p a n = some (r,c) := by
    obtain ⟨i,eq⟩ := affine_residue p (prime_to_hundred hm) d r
    refine ⟨100*i.val+d,?_⟩
    rw [state,ite_eq_right (by omega),tags]
    exact congrArg (fun t => some (t,c)) (Fin.ext eq)
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl|rfl|rfl
  · exact words 17 (by decide) (tag17 hm h)
  · exact words 1 (by decide) (tag1 hm h)
  exact words 16 (by decide) (tag16 hm h)

end Greedy.Decimal
