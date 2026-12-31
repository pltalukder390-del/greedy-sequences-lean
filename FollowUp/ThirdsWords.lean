module

public import FollowUp.ThirdsGrid
public import FollowUp.FactorUpper

/-!
# Three words in every sufficiently long interval

The finite count uses all complete factors in one interval. A window of
length n at least two already determines its starting residue modulo 3.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Factors Several Finset
open scoped Classical

variable {x y n m t : ℕ}

def bit (x : ℕ) := Occurs seq x

theorem phase (hn : 2 ≤ n) :
    word bit n x = word bit n y ↔ x%3=y%3 := by
  constructor
  · intro e
    have u := Set.ext_iff.mp e ⟨0,by omega⟩
    have v := Set.ext_iff.mp e ⟨1,by omega⟩
    change Occurs seq ↑(x+1+0) ↔ Occurs seq ↑(y+1+0) at u
    change Occurs seq ↑(x+1+1) ↔ Occurs seq ↑(y+1+1) at v
    rw [occurs,occurs] at u v
    omega
  intro eq
  apply Set.ext
  intro i
  change Occurs seq ↑(x+1+i.val) ↔ Occurs seq ↑(y+1+i.val)
  rw [occurs,occurs]
  omega

theorem distinct (hn : 2 ≤ n) (t : ℕ) :
    Function.Injective (fun i : Fin 3 => word bit n (t+i.val)) := by
  intro i j eq
  have := (phase hn).mp eq
  apply Fin.ext
  omega

theorem infinite_count (hn : 2 ≤ n) : count bit n = 3 := by
  apply le_antisymm _ (Factors.lower (distinct hn 0))
  have hi := Factors.upper (P := bit) (n := n) (fun x => (⟨x%3,by omega⟩ : Fin 3))
    (fun x y e => (phase hn).mpr (congrArg Fin.val e))
  rwa [Fintype.card_fin] at hi

/-- Complete words of length n in the interval [t+1,t+m]. -/
noncomputable def sample (P : ℕ → Prop) (n t m : ℕ) :=
  (range (m+1-n)).image (fun i => word P n (t+i))

theorem finite_count (hn : 2 ≤ n) (hm : n+2 ≤ m) (t : ℕ) :
    (sample bit n t m).card = 3 := by
  have e : sample bit n t m =
      (univ : Finset (Fin 3)).image (fun i => word bit n (t+i.val)) := by
    apply Finset.ext
    intro w
    simp only [sample,mem_image,mem_range,mem_univ,true_and]
    constructor
    · rintro ⟨i,_,rfl⟩
      refine ⟨⟨i%3,by omega⟩,(phase hn).mpr ?_⟩
      dsimp
      omega
    rintro ⟨i,rfl⟩
    exact ⟨i.val,by omega,rfl⟩
  rw [e,card_image_of_injective _ (distinct hn t),card_univ,Fintype.card_fin]

theorem observation {F G : Form} {a : ℕ → ℤ} (h : Run F G a) (f : Rule F) (g : Rule G)
    (u : Positive.Ones F) (v : 3 ∣ alternating G) (lo : 2 ≤ n) (hi : n ≤ 1024) :
    (sample (fun x => Occurs a x) n 4095 (2^25-4096)).card = 3 := by
  rw [h.unique (from_sum f g u v)]
  exact finite_count lo (by omega) _

end Greedy.Thirds
