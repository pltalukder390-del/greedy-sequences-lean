module

public import FollowUp.ThirdsTail

/-!
# The last exception would force three consecutive omissions

This argument uses only a positive first rule with two endpoint units
at distance three and a second nonnegative rule of sum at least three.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several

variable {a : ℕ → ℤ} {F G : Form} {z : ℤ} {i : ℕ}

theorem last_exception (p : ∃ b, Tail a b 0) :
    Tail a 1 0 ∨ ∃ z : ℤ, 0 < z ∧ Tail a (z+1) 0 ∧ ¬ (Occurs a z ↔ ¬ 3 ∣ z) := by
  classical
  obtain ⟨b,t⟩ := p
  have ex : ∃ n : ℕ, Tail a ((n:ℤ)+1) 0 :=
    ⟨b.toNat,fun x hx => t x (by omega)⟩
  let k := Nat.find ex
  have kt : Tail a ((k:ℤ)+1) 0 := Nat.find_spec ex
  by_cases eq : k=0
  · left; simpa [eq] using kt
  right
  refine ⟨k,by omega,kt,?_⟩
  intro ok
  apply Nat.find_min ex (show k-1<k by omega)
  intro x hx
  by_cases e : x=k
  · simpa [e] using ok
  exact kt _ (by omega)

theorem anomaly (h : Run F G a) (f : Rule F) (g : Rule G)
    (head : 0 < F.c 0) (s : F.slope=2) (len : F.d=3) (big : 3 ≤ G.slope)
    (pos : 0 < z) (t : Tail a (z+1) 0) (bad : ¬ (Occurs a z ↔ ¬ 3 ∣ z)) :
    z%3=1 ∧ Output F a (z-2) ∧ Output F a z := by
  obtain ⟨k,lo,hi⟩ := h.bracket pos
  have up : a (k+3) < F.value a k := by
    rw [← len]
    exact f.forward.above a h.pos k _ (h.pos _)
  have jump : a (k+3) = a (k+1)+3 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      t.skip h (show z+1 ≤ a (k+1) by omega)
  have v : 3 ∣ F.value a k := by
    by_contra ne
    exact h.omit f.forward ⟨k,rfl⟩ ((t _ (by omega)).mpr (by omega))
  rw [end_eval f head s,len] at v
  have n := (t (a (k+1)) (by omega)).mp ⟨_,rfl⟩
  have miss : ¬ Occurs a z := by
    intro hit
    have eq : a k = z := by
      by_contra u
      exact h.between (i := k) (by omega) hi hit
    exact bad ⟨fun _ => by omega,fun _ => hit⟩
  have nd : ¬ 3 ∣ z := by
    intro dvd
    exact bad ⟨fun p => (miss p).elim,fun r => (r dvd).elim⟩
  have gap : a k < z := lt_of_le_of_ne lo (fun e => miss ⟨k,e⟩)
  have nxt (x : ℤ) (l : z < x) (lt : x < a (k+1)) : 3 ∣ x := by
    by_contra ndv
    exact h.between (gap.trans l) lt ((t _ (by omega)).mpr (by omega))
  have small : a (k+1) ≤ z+2 := by
    by_contra! e
    have := nxt (z+1) (by omega) (by omega)
    have := nxt (z+2) (by omega) e
    omega
  have earlier : a (k+1)=z+2 → 3 ∣ z+1 := fun e => nxt (z+1) (by omega) (by omega)
  have bound := h.gap_four f g big k
  have spec : z%3=1 ∧ a k=z-3 ∧ a (k+1)=z+1 := by
    rcases (show z%3=1 ∨ z%3=2 by omega) with rem|rem <;>
      rcases (show a (k+1)=z+1 ∨ a (k+1)=z+2 by omega) with ex|ex <;> omega
  have := h.pos k
  obtain ⟨u,_,w⟩ := h.triple f g big (x := z-2) (by omega)
    (h.between (i := k) (by omega) (by omega))
    (h.between (i := k) (by omega) (by omega))
    (h.between (i := k) (by omega) (by omega))
  rw [show z-2+2=z by omega] at w
  exact ⟨spec.1,u,w⟩

theorem two_apart (h : Run F G a) (f : Rule F) (head : 0 < F.c 0) (s : F.slope=2)
    (len : F.d=3) (u : Output F a (z-2)) (v : F.value a i=z) :
    1 ≤ i ∧ a (i+3)=a (i+2)+1 := by
  obtain ⟨j,e⟩ := u
  have lt : j < i := (f.ordered h.inc).lt_iff_lt.mp (by omega)
  have := h.inc lt
  have := h.inc (show i+2 < i+3 by omega)
  have := h.inc.monotone (show j+3 ≤ i+2 by omega)
  rw [end_eval f head s,len] at e v
  omega

end Greedy.Thirds
