module

public import FollowUp.ShapeCount

/-!
# The exact minimum for all positive coefficients below the critical lag
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

variable {u v d : ℕ} {a : ℕ → ℤ}

theorem exact_size (h : Law u v d a) (hd : d<u+v) :
    Minimal a (u+v) (size u v d) ∧ 3≤size u v d ∧ size u v d≤9 := by
  let p := fromLaw h hd
  have eq : ((u+v:ℕ):ℤ)=p.s := Nat.cast_add u v
  have H := realize h hd
  have g := H.minimal eq H.roster
  have k := p.card
  rw [←size_eq h hd]
  exact ⟨k.1 ▸ g,k.2⟩

theorem below {u v d : ℕ} (hu : 0<u) (hv : 0<v) (hd : 0<d) (ds : d<u+v) :
    let F := form u v d hv
    (∃! a, F.Run a) ∧
      ∀ a, F.Run a → (∀ i, F.value a i = (u:ℤ)*a i+(v:ℤ)*a (i+d)) ∧
        Minimal a (u+v) (size u v d) ∧ 3≤size u v d ∧ size u v d≤9 := by
  exact ⟨existence hu hv hd,fun a h => ⟨value hv hd u a,exact_size (rule hu hv hd h) ds⟩⟩

theorem sizes : size 1 1 1=3 ∧ size 2 1 1=4 ∧ size 1 3 2=5 ∧ size 1 2 2=6 ∧
    size 2 2 3=7 ∧ size 5 3 5=8 ∧ size 2 4 3=9 := by decide

end Greedy.Lag.Below
