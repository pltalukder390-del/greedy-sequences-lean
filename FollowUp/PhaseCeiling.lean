module

public import FollowUp.PhaseFloor

/-!
# Uniform bounds above, including each return to the idle state
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Phase
open Finset Several Drift

theorem upper_tables :
    (∀ u < initWord.length, seedCoeff u≤36) ∧
    (∀ u < evenWord.length, coeff evenWord 0 u≤132) ∧
    (∀ u < oddWord.length, coeff oddWord 1 u≤132) := by decide +kernel

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ}
variable (r : Run (P L h) Q a)
include r

theorem idle_ceiling (lo : opening L a i≤j) (hi : j≤entry L a i) :
    height L a j≤height L a (opening L a i) := by
  obtain ⟨p,c,t,e⟩ := resting r i
  rw [e] at c
  have q := r.inc.injective (e.trans (idle r p t c).2.symm)
  let m := (j-opening L a i)/2
  have pos : opening L a i+2*m≤j ∧ j≤opening L a i+2*m+1 := by unfold m; omega
  have short (u : ℕ) (l : u≤t) :
      Clear L a (a (opening L a i)) (a (opening L a i)+5*(u:ℤ)) := by
    intro x; have := c x; omega
  have s := short m (by omega)
  have b := idle_height r p m s le_rfl (by omega)
  rcases (show j=opening L a i+2*m ∨ j=opening L a i+2*m+1 by omega) with l|l
  · rw [l]; omega
  have u := (idle r p m s).2
  have v := (idle r p (m+1) (short _ (by omega))).2
  rw [show opening L a i+2*(m+1)=opening L a i+2*m+1+1 by omega] at v
  have := descent (L:=L) (a:=a) (k:=opening L a i+2*m) (by omega)
  rw [l]
  omega

theorem event_ceiling (lo : entry L a i≤j) (hi : j<lastIdx L a i) :
    2*height L a j≤3*height L a i+132*(L:ℤ) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lo
  unfold lastIdx span at hi
  split at hi
  next p =>
    have l : u<evenWord.length := Nat.lt_of_add_lt_add_left hi
    have z := mul_le_mul_of_nonneg_left (upper_tables.2.1 u l) (Int.natCast_nonneg L)
    have f := height_word r (even_word r p).2.2 l
    rw [p] at f
    push_cast at f
    linarith only [f,z,Int.natCast_nonneg u]
  next p =>
    have o : i%2=1 := by omega
    have l : u<oddWord.length := Nat.lt_of_add_lt_add_left hi
    have z := mul_le_mul_of_nonneg_left (upper_tables.2.2 u l) (Int.natCast_nonneg L)
    have f := height_word r (odd_word r o).2.2 l
    rw [o] at f
    push_cast at f
    linarith only [f,z,Int.natCast_nonneg u]

theorem exit_ceiling (i : ℕ) :
    2*height L a (lastIdx L a i)≤3*height L a i+132*(L:ℤ) := by
  have step (k : ℕ) (lo : entry L a i≤k) (e : lastIdx L a i=k+1)
      (q : a (k+1)=a k+4) : 2*height L a (lastIdx L a i)≤3*height L a i+132*(L:ℤ) := by
    have f := event_ceiling r lo (by omega)
    have := r.inc (show k+1<k+1+1 by omega)
    have := descent (L:=L) (a:=a) (k:=k) (by omega)
    rw [e]
    omega
  by_cases p : i%2=0
  · obtain ⟨_,_,t⟩ := even_word r p
    apply step (entry L a i+9) (by omega) (by simp [lastIdx,span,p])
    have x := from_trace (n:=9) t (by decide)
    have y := from_trace (n:=10) t (by decide)
    change a (entry L a i+9)=a (entry L a i)+20 at x
    change a (entry L a i+10)=a (entry L a i)+24 at y
    rw [show entry L a i+9+1=entry L a i+10 by omega]
    omega
  obtain ⟨_,_,t⟩ := odd_word r (show i%2=1 by omega)
  apply step (entry L a i+20) (by omega) (by simp [lastIdx,span,p])
  have x := from_trace (n:=20) t (by decide)
  have y := from_trace (n:=21) t (by decide)
  change a (entry L a i+20)=a (entry L a i)+42 at x
  change a (entry L a i+21)=a (entry L a i)+46 at y
  rw [show entry L a i+20+1=entry L a i+21 by omega]
  omega

end Greedy.Switch.Phase
