module

public import FollowUp.RaysCode

/-!
# Uniform coverage of every binary word and a necessary oscillation
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch.Rays
open Finset Several Drift Phase

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i j k n : ℕ} {m t u v w : ℕ}
variable {N W : ℕ}

theorem sufficient (m : ℕ) : 2^m*2^(2*m)≤3^(2*m) := by
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem distance {z : ℤ} (e : (2:ℤ)^(m+1) ∣ z-2^m) : (2:ℤ)^m≤|z| := by
  obtain ⟨p,q⟩ := e
  have f : z=2^m*(2*p+1) := by rw [pow_succ] at q; linarith
  rw [f,abs_mul,abs_of_pos (show (0:ℤ)<2^m by positivity)]
  apply le_mul_of_one_le_right (by positivity)
  rcases le_total 0 (2*p+1) with l|l
  · rw [abs_of_nonneg l]; omega
  rw [abs_of_nonpos l]
  omega

variable (r : Run (P L h) Q a)
include r

theorem encode (xs : List (Fin 2)) (N : ℕ) (s : 2^xs.length*2^t≤3^t) :
    ∃ n, N≤n ∧ n<N+11*(10*L)^(t+2) ∧ Good L a n ∧ Reads L a n xs := by
  obtain ⟨z,f⟩ := force_word r xs
  obtain ⟨n,x,y,u,v⟩ := residues r N s z
  exact ⟨n,x,y,u,f n u v⟩

theorem upper (N : ℕ) (s : 2^m*2^t≤3^t) :
    Covers L a N (11*(10*L)^(t+2)) m := by
  intro xs e
  subst m
  obtain ⟨n,x,y,_,f⟩ := encode r xs N s
  exact ⟨n,x,y,f⟩

theorem word_residue (xs : List (Fin 2)) :
    ∃ z : ℤ, ∀ n, Good L a n →
      (Reads L a n xs ↔ (2:ℤ)^xs.length ∣ disc L a n-z) := by
  obtain ⟨z,f⟩ := force_word r xs
  obtain ⟨k,_,_,p,d⟩ := residues r 0 (sufficient xs.length) z
  refine ⟨z,fun n q => ⟨fun e => ?_,f n q⟩⟩
  convert dvd_add (same_residue e (f k p d)) d using 1
  ring

theorem covers_residues (p : Covers L a N W m) (z : ℤ) :
    ∃ n, N≤n ∧ n<N+W ∧ (2:ℤ)^m ∣ disc L a n-z := by
  obtain ⟨k,_,_,q,d⟩ := residues r 0 (sufficient m) z
  obtain ⟨xs,len,g⟩ := read_good r m q
  obtain ⟨n,l,u,e⟩ := p xs len
  have f := same_residue e g
  rw [len] at f
  refine ⟨n,l,u,?_⟩
  convert dvd_add f d using 1
  ring

theorem necessary (p : Covers L a N W (m+1)) :
    ∃ n, N≤n ∧ n<N+W ∧ (2:ℤ)^m≤|disc L a n-disc L a N| := by
  obtain ⟨n,l,u,q⟩ := covers_residues r p (disc L a N+2^m)
  rw [← sub_sub] at q
  exact ⟨n,l,u,distance q⟩

end Greedy.Switch.Rays
