module

public import FollowUp.Fiber
public import FollowUp.WindowEdges

/-!
# Exact densities of residue classes and of the maximal forced window
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Binary
open Several ShortGaps

variable {a : ℕ → ℤ} {k r : ℕ}

namespace ST

theorem all_densities (h : Process a) (lt : r < 2^k) :
    Fiber a k r (machine.mass weights machine.mark k r).toNat 562 :=
  machine.all_fibers weights (correct h) stationary synchronizing (by decide) lt

def mod4 (i : Fin 4) : ℕ := [256,132,132,124][i.val]?.getD 0
def mod8 (i : Fin 8) : ℕ := [256,158,151,129,256,106,113,119][i.val]?.getD 0

set_option maxRecDepth 8192 in
theorem fourths (h : Process a) (i : Fin 4) : Fiber a 2 i.val (mod4 i) 281 := by
  have E : ∀ j : Fin 4, machine.mass weights machine.mark 2 j.val = 2*(mod4 j:ℤ) := by
    decide +kernel
  exact machine.fiber weights (f := 2) (correct h) i.isLt stationary synchronizing
    (by decide) (by decide) rfl (E i)

set_option maxRecDepth 8192 in
theorem eighths (h : Process a) (i : Fin 8) : Fiber a 3 i.val (mod8 i) 281 := by
  have E : ∀ j : Fin 8, machine.mass weights machine.mark 3 j.val = 2*(mod8 j:ℤ) := by
    decide +kernel
  exact machine.fiber weights (f := 2) (correct h) i.isLt stationary synchronizing
    (by decide) (by decide) rfl (E i)

end ST
namespace TU

theorem all_densities (h : Run T U a) (lt : r < 2^k) :
    Fiber a k r (machine.mass weights machine.mark k r).toNat 41475456 :=
  machine.all_fibers weights (correct h) stationary synchronizing (by decide) lt

def mod4 (i : Fin 4) : ℕ := [412398,618086,531248,323516][i.val]?.getD 0
def mod8 (i : Fin 8) : ℕ :=
  [531248,590658,531759,350944,293548,645514,530737,296088][i.val]?.getD 0

set_option maxRecDepth 8192 in
theorem fourths (h : Run T U a) (i : Fin 4) : Fiber a 2 i.val (mod4 i) 648054 := by
  have E : ∀ j : Fin 4, machine.mass weights machine.mark 2 j.val = 64*(mod4 j:ℤ) := by
    decide +kernel
  exact machine.fiber weights (f := 64) (correct h) i.isLt stationary synchronizing
    (by decide) (by decide) rfl (E i)

set_option maxRecDepth 8192 in
theorem eighths (h : Run T U a) (i : Fin 8) : Fiber a 3 i.val (mod8 i) 648054 := by
  have E : ∀ j : Fin 8, machine.mass weights machine.mark 3 j.val = 64*(mod8 j:ℤ) := by
    decide +kernel
  exact machine.fiber weights (f := 64) (correct h) i.isLt stationary synchronizing
    (by decide) (by decide) rfl (E i)

theorem window_iff (h : Run T U a) (n : ℕ) :
    Window a (2*(n:ℤ)+2) ↔ ¬ Occurs a ↑(8*n+5) := by
  have e := (laws8 h (show 0 < 2*(n:ℤ)+1 by omega)).1
  rw [show 4*(2*(n:ℤ)+1)+1 = ↑(8*n+5) by omega,
    show 2*(n:ℤ)+1-1=2*(n:ℤ)+2-2 by omega,
    show 2*(n:ℤ)+1=2*(n:ℤ)+2-1 by omega] at e
  rw [e]
  constructor
  · rintro ⟨_,_,w⟩
    exact ⟨(w _ (by omega) (by omega)).mpr (.inl rfl),
      (w _ (by omega) (by omega)).mpr (.inr (.inl rfl))⟩
  rintro ⟨l,r⟩
  have p : 0 < n := by
    by_contra! v
    exact r ⟨0,by rw [h.first]; omega⟩
  exact windowTU h (by omega) (by omega) l r

noncomputable def windows (a : ℕ → ℤ) (n : ℕ) : ℤ := by
  classical
  exact ∑ i ∈ range n, if Window a (2*(i:ℤ)+2) then (1:ℤ) else 0

theorem window_count (h : Run T U a) (n : ℕ) : windows a n + samples a 8 5 n = n := by
  classical
  unfold windows samples
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ ∈ range n, (1:ℤ) := by
      apply sum_congr rfl
      intro i _
      by_cases y : Occurs a ↑(8*i+5)
      · rw [ite_eq_right (mt (window_iff h i).mp (not_not.mpr y)),ite_eq_left y]; omega
      rw [ite_eq_left ((window_iff h i).mpr y),ite_eq_right y]; omega
    _ = _ := by simp

set_option maxRecDepth 8192 in
theorem frequency (h : Run T U a) :
    ∀ K : ℕ, 0 < K → ∃ N : ℕ, ∀ n, N ≤ n →
      (K:ℤ)*|324027*windows a n - 1270*n| ≤ n := by
  have v : Fiber a 3 5 322757 324027 := machine.fiber weights (f := 128)
    (correct h) (by decide) stationary synchronizing (by decide) (by decide) rfl (by decide +kernel)
  intro K kp
  obtain ⟨N,u⟩ := v.2 K kp
  refine ⟨N,?_⟩
  intro n lo
  have t : (K:ℤ)*|324027*samples a 8 5 n - 322757*n| ≤ n := u n lo 1 (by decide) 0
  rw [show 324027*windows a n - 1270*n = -(324027*samples a 8 5 n - 322757*n)
    by have := window_count h n; omega,abs_neg]
  exact t

end TU
end Greedy.Binary
