module

public import Conjectures.Nonpositive.Quiet

/-!
# A repeated local pattern suffices at zero coefficient sum

A translation of the window leaves the trial output unchanged. A smaller
rejected candidate at a quiet step cannot have the same output as an
accepted candidate at any other step, even a much later one.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Form

variable {F : Form} {a : ℕ → ℤ} {n m T : ℕ}

theorem shift_zero (hs : F.slope = 0) (same : Matches a (F.d-1) n m) (x : ℤ) :
    F.trial a m (x+(a m-a n)) = F.trial a n x := by
  have ht : (∑ r ∈ range F.d, F.c r * a (m+r)) =
      ∑ r ∈ range F.d, F.c r * (a (n+r)+(a m-a n)) :=
    sum_congr rfl (fun r hr => by rw [same _ (by have := mem_range.mp hr; omega)])
  unfold slope at hs
  rw [trial,trial,ht]
  simp only [mul_add,sum_add_distrib,← sum_mul]
  linarith [congrArg (· * (a m-a n)) hs]

theorem transport_le (h : F.Run a) (hs : F.slope = 0) (hq : F.Quiet a m)
    (same : Matches a (F.d-1) n m) :
    a (m+F.d) ≤ a (n+F.d)+(a m-a n) := by
  by_contra! bad
  have hd := zero_len hs
  have lo : a (m+F.d-1) < a (n+F.d)+(a m-a n) := by
    rw [show m+F.d-1 = m+(F.d-1) by omega,same _ le_rfl]
    have := h.inc (show n+(F.d-1) < n+F.d by omega)
    omega
  obtain ⟨i,hi⟩ := Quiet.rejected h hq hd lo bad
  rw [shift_zero hs same] at hi
  exact h.avoids n i hi.symm

theorem transport_step (h : F.Run a) (hs : F.slope = 0) (h₁ : F.Quiet a n)
    (h₂ : F.Quiet a m) (same : Matches a (F.d-1) n m) :
    Matches a F.d n m := by
  intro i hi
  by_cases ht : i ≤ F.d-1
  · exact same _ ht
  have := transport_le h hs h₂ same
  have := transport_le h hs h₁ same.symm
  rw [show i = F.d by omega]
  omega

theorem period_of_quiet_match (h : F.Run a) (hs : F.slope = 0)
    (quiet : ∀ i ≥ T, F.Quiet a i)
    (hn : T ≤ n) (hlt : n < m) (same : Matches a (F.d-1) n m) : PeriodicGaps a := by
  have hd := zero_len hs
  have all (r : ℕ) : Matches a F.d (n+r) (m+r) := by
    induction r with
    | zero => exact transport_step h hs (quiet _ hn) (quiet _ (by omega)) same
    | succ r ih =>
      apply transport_step h hs (quiet _ (by omega)) (quiet _ (by omega))
      intro j hj
      have h1 := ih 1 hd
      have hj' := ih (1+j) (by omega)
      rw [← Nat.add_assoc,← Nat.add_assoc] at hj'
      rw [← Nat.add_assoc n r,← Nat.add_assoc m r]
      omega
  refine ⟨n,m-n,by omega,fun i hi => ?_⟩
  have h1 := all (i-n) 1 hd
  rw [show n+(i-n) = i by omega,show m+(i-n) = i+(m-n) by omega] at h1
  omega

theorem periodic_of_frequent_short (h : F.Run a) (hs : F.slope = 0)
    (quiet : ∀ i ≥ T, F.Quiet a i) {D : ℤ}
    (freq : ∀ N : ℕ, ∃ n ≥ N, a (n+F.d)-a n ≤ D) :
    PeriodicGaps a := by
  obtain ⟨φ,mono,hφ⟩ := Nat.exists_strictMono_subsequence
    (P := fun n => T ≤ n ∧ a (n+F.d)-a n ≤ D) (fun N => by
      obtain ⟨n,hn,hb⟩ := freq (N+T+1)
      exact ⟨n,by omega,by omega,hb⟩)
  let key (j : ℕ) : Fin F.d → ↥(Icc (0:ℤ) D) := fun i =>
    ⟨a (φ j+i.val)-a (φ j),mem_Icc.mpr (by
      have := i.isLt
      have := h.inc.monotone (show φ j+i.val ≤ φ j+F.d by omega)
      have := h.inc.monotone (show φ j ≤ φ j+i.val by omega)
      have := (hφ j).2
      omega)⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite key
  have same : Matches a (F.d-1) (φ i) (φ j) := by
    intro r hr
    have := zero_len hs
    have he' : a (φ i+r)-a (φ i) = a (φ j+r)-a (φ j) :=
      congrArg Subtype.val (congrFun he ⟨r,by omega⟩)
    omega
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact period_of_quiet_match h hs quiet (hφ _).1 (mono hl) same
  · exact period_of_quiet_match h hs quiet (hφ _).1 (mono hl) same.symm

end Greedy.Form
