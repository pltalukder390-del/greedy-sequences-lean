module

public import FollowUp.NineCross
public import FollowUp.NineSigned

/-!
# The two tests are jointly equivalent to the original greedy rule
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

namespace Trace
variable {p : Spec} {s : ℕ → Cell} {m n : ℕ}

theorem accepts (h : Trace p s) (law : Predictions p s) (b : Prior s m n) :
    (s n).take=true ↔
      Allowed p.first (listOf s) m n ∧ Allowed p.second (listOf s) m n := by
  have t : 0<3*(n/3)+n%3 := by rw [Nat.div_add_mod]; exact b.pos
  have w := h.flags law (Nat.mod_lt n (by decide : 0<3)) t
  rw [h.cross_eq _ (Nat.mod_lt _ (by decide)),Nat.div_add_mod] at w
  rw [h.positive b,←h.signed b]
  exact w

/-- Any pair of tests equivalent to admission at the cut gives the unique run. -/
theorem toRun (h : Trace p s) {F G : Form}
    (law : ∀ {m n}, Prior s m n → ((s n).take=true ↔
      Allowed F (listOf s) m n ∧ Allowed G (listOf s) m n)) :
    Run F G (listOf s) where
  first := by simp [listOf,term]
  inc i j l := Int.ofNat_lt.mpr (h.order l)
  accepts i _ := (law (h.prior_term i)).mp (h.taken i)
  least i x l f g := by
    by_contra! u
    unfold listOf at u l
    have b := h.pos i
    have t := h.prior_between (show term s i<x.toNat by omega)
      (show x.toNat≤term s (i+1) by omega)
    have v := (law t).mpr (by rw [Int.toNat_of_nonneg (by omega)]; exact ⟨f,g⟩)
    have z := (h.at_cut (show term s i≤x.toNat by omega)
      (show x.toNat<term s (i+1) by omega)).2.1.mp v
    omega

theorem run (h : Trace p s) (law : Predictions p s) : Run p.first p.second (listOf s) :=
  h.toRun (fun b => h.accepts law b)

theorem gap (h : Trace p s) (i : ℕ) :
    listOf s (i+1)-listOf s i = (s (term s i)).right ∧
    listOf s (i+1)-listOf s i ≤ p.G := by
  have := h.right (term s i)
  unfold listOf
  rw [term]
  omega

theorem peak (h : Trace p s) (b : (s n).take=true) (w : (s n).right=p.G) :
    ∃ i, listOf s (i+1)-listOf s i = p.G := by
  obtain ⟨i,rfl⟩ := h.image.mp b
  exact ⟨i,by rw [(h.gap i).1,w]⟩

theorem resolve (h : Trace p s) (law : Predictions p s)
    (aut : Automatic 3 (fun n => Occurs (listOf s) n))
    (w : ∃ n, (s n).take=true ∧ (s n).right=p.G) : Conjecture p := by
  refine ⟨⟨_,h.run law,fun _ a => a.unique (h.run law)⟩,fun a t => ?_⟩
  rw [t.unique (h.run law)]
  obtain ⟨_,b,c⟩ := w
  exact ⟨aut,fun i => (h.gap i).2,h.peak b c⟩

end Trace

end Greedy.Ternary
