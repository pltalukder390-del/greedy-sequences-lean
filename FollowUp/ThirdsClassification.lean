module

public import FollowUp.ThirdsCriterion

/-!
# Exactly when two nonnegative forms give the modulo-three sequence

The very first hole forces a pair of ones. Alternating residues then
test the other rule at every position.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open ShortGaps Several

variable {F G : Form} {a : ℕ → ℤ}

theorem produces_three (f : Rule F) (u : Output F seq 3) : Positive.Ones F := by
  obtain ⟨j,e⟩ := u
  have v : seq (j+F.d) < F.value seq j :=
    f.forward.above seq base.pos j _ (base.pos _)
  rw [e] at v
  have wide := f.wide
  have one : F.d = 1 := by unfold seq at v; omega
  have j0 : j = 0 := by unfold seq at v; omega
  rw [Positive.pair one,j0,show seq 0 = 1 by decide,show seq (0+1) = 2 by decide] at e
  have last := f.last
  have z := f.nonnegative 0 wide
  exact ⟨one,by omega,by omega⟩

theorem contains_sum (h : Run F G seq) (f : Rule F) (g : Rule G) :
    Positive.Ones F ∨ Positive.Ones G := by
  have hole : ¬ Occurs seq 3 := by rw [occurs]; omega
  exact (h.cover f g (by decide) hole).imp (produces_three f) (produces_three g)

theorem valid_partner (h : Run F G seq) (g : Rule G) : 3 ∣ alternating G := by
  apply (positive_iff g.wide (by have := g.large; omega)).mp
  apply (concurrent g.wide).mpr
  intro j
  have no : ¬ Occurs seq (G.value seq j) := by
    rintro ⟨i,e⟩
    exact h.swap.avoids g.wide j i e.symm
  rw [occurs] at no
  unfold Safe
  omega

theorem ones_run (f : Rule F) (u : Positive.Ones F) : F.Run seq := by
  have p : Positive F :=
    ⟨f.wide,by rw [u.2.1]; decide,f.last,f.nonnegative⟩
  have e : F.compute = seq := funext (Positive.ones_formula u p.survives)
  exact e ▸ p.survives

theorem from_sum (f : Rule F) (g : Rule G) (h : Positive.Ones F) (u : 3 ∣ alternating G) :
    Run F G seq := by
  have v := (positive_iff g.wide (by have := g.large; omega)).mpr u
  exact (inherit_iff h.1 (ones_run f h)).mpr ((inherit_iff rfl base).mp v)

theorem criterion (f : Rule F) (g : Rule G) :
    Run F G seq ↔
      (Positive.Ones F ∧ 3 ∣ alternating G) ∨ (Positive.Ones G ∧ 3 ∣ alternating F) := by
  constructor
  · intro h
    exact (contains_sum h f g).imp (fun u => ⟨u,valid_partner h g⟩)
      (fun v => ⟨v,valid_partner h.swap f⟩)
  rintro (⟨u,v⟩|⟨u,v⟩)
  · exact from_sum f g u v
  exact (from_sum g f u v).swap

theorem set_eq_iff (h : Run F G a) (f : Rule F) (g : Rule G) :
    (∀ x : ℤ, Occurs a x ↔ 0 < x ∧ ¬ 3 ∣ x) ↔
      (Positive.Ones F ∧ 3 ∣ alternating G) ∨ (Positive.Ones G ∧ 3 ∣ alternating F) := by
  rw [← criterion f g]
  constructor
  · intro eq
    have e : a = seq := by
      funext j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        obtain ⟨i,ei⟩ := (occurs _).mpr ((eq (a j)).mp ⟨j,rfl⟩)
        obtain ⟨l,el⟩ := (eq _).mpr ((occurs (seq j)).mp ⟨j,rfl⟩)
        have lo : j ≤ i := by
          by_contra! bad
          exact (h.inc bad).ne ((ih i bad).trans ei)
        have hi : j ≤ l := by
          by_contra! bad
          exact (base.inc bad).ne ((ih l bad).symm.trans el)
        exact le_antisymm ((h.inc.monotone hi).trans_eq el)
          ((base.inc.monotone lo).trans_eq ei)
    exact e ▸ h
  intro run x
  rw [h.unique run,occurs]

end Greedy.Thirds
