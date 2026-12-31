module

public import FollowUp.ManyFive

/-!
# Arithmetic of the remaining progression
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

def hole (j : ℕ) : ℤ := 9*(j:ℤ)+12
def point (j : ℕ) : ℤ := 9*(j:ℤ)+10
def ray (t : ℕ) : ℤ := 9*(t:ℤ)+4

def Need (j : ℕ) : Prop := j%3 ≠ 2
def Supplied (T : Set ℤ) : Prop :=
  ∀ j, Need j → point j ∈ T ∨ ∃ t, t ≤ j ∧ ray t ∈ T

variable {P : Form} {h : ℤ} {j t : ℕ} {T : Set ℤ}

theorem hole_out (j : ℕ) : ¬ Occurs nonet (hole j) := by
  rw [nonet_spec,s9,r9,hole]; omega

theorem signed_hole (c : Clean T) (j : ℕ) :
    Hit nonet T (hole j) ↔ point j ∈ T ∨ ∃ t, t ≤ j ∧ ray t ∈ T := by
  constructor
  · rintro ⟨h,m,i,e⟩
    have := c.up h m
    unfold hole at e
    rcases marks9 h i with a|⟨k,l,a⟩
    · left; rwa [show point j = h by unfold point; omega]
    right
    refine ⟨((h-4)/9).toNat,by omega,?_⟩
    rwa [show ray ((h-4)/9).toNat = h by unfold ray; omega]
  rintro (p|⟨t,le,m⟩)
  · exact ⟨_,p,0,by rw [mark0,point,hole]; omega⟩
  exact ⟨_,m,4*(j-t)+3,by rw [mark3,ray,hole]; omega⟩

theorem one_two_value (w : Two P 1 2) (i : ℕ) :
    P.value nonet i = nonet i + 2*nonet (i+1) := by
  rw [two_entries w.1,w.2.1,w.2.2,one_mul]

theorem one_two_rows (w : Two P 1 2) (i : ℕ) :
    P.value nonet i = 5 ∨ ∃ k : ℤ, 0 ≤ k ∧
       (P.value nonet i = 27*k+10 ∨ P.value nonet i = 27*k+18 ∨
        P.value nonet i = 27*k+23 ∨ P.value nonet i = 27*k+30) := by
  obtain ⟨k,l,a⟩ := nonet_cases i
  rw [one_two_value w]
  by_cases u : nonet i = 1
  · left; omega
  exact Or.inr ⟨k,l,by omega⟩

theorem one_two_out (w : Two P 1 2) (i : ℕ) : ¬ Occurs nonet (P.value nonet i) := by
  rw [nonet_spec,s9,r9]
  rcases one_two_rows w i with a|⟨k,l,a⟩ <;> omega

theorem positive_hole (w : Two P 1 2) (j : ℕ) :
    Output P nonet (hole j) ↔ ¬ Need j := by
  unfold Need hole
  constructor
  · rintro ⟨i,e⟩
    rcases one_two_rows w i with a|⟨k,l,a⟩ <;> omega
  intro ng
  exact ⟨4*(j/3)+4,by rw [one_two_value w,Nat.add_assoc,nrow4,nrow5]; omega⟩

theorem must_supply (p : Positive P) (r : Presents P T nonet) (w : Two P 1 2) :
    Supplied T := by
  intro j n
  apply (signed_hole (clean9 r) j).mp
  exact (r.covers p (clean9 r).up _ (by unfold hole; omega) (hole_out j)).resolve_left
    (fun e => (positive_hole w j).mp e n)

end Greedy.Many
