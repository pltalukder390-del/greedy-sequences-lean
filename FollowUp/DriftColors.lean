module

public import FollowUp.DriftAverage
public import FollowUp.DriftCommon

/-!
# Unbounded discrepancy rules out every finite block coloring
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Drift
open Finset

variable {s r : ℕ} {p q C : ℤ} {D : ℕ → ℤ}

theorem recurrent {σ : Type} [Finite σ] (key : ℕ → σ) :
    ∃ T : ℕ, 0<T ∧ ∀ t : ℕ, T≤t → ∀ N : ℕ, ∃ k, N≤k ∧ key t=key k := by
  classical
  let : Fintype σ := Fintype.ofFinite _
  let stop (c : σ) : ℕ :=
    if u : ∃ n, ∀ k, n≤k → c≠key k then u.choose else 0
  obtain ⟨c,_,maximal⟩ := exists_max_image univ stop ⟨key 0,mem_univ _⟩
  refine ⟨stop c+1,by omega,?_⟩
  intro t ht N
  by_contra! bad
  have u : ∃ n, ∀ k, n≤k → key t≠key k := ⟨N,bad⟩
  have bound := maximal (key t) (mem_univ _)
  have e : stop (key t)=u.choose := by unfold stop; rw [dite_eq_left u]
  exact u.choose_spec t (by omega) rfl

theorem Law.independent (h : Law s p q C D) (u : Unbounded D)
    (hr : 1<r) (nc : ¬Common r s) : ¬Colored r D := by
  rintro ⟨σ,fs,key,ok⟩
  let : Finite σ := fs
  obtain ⟨T,tp,tail⟩ := recurrent key
  obtain ⟨t,ht,large⟩ := h.unbounded_block u tp
  obtain ⟨x,bad⟩ := large (distance s q C t)
  have xp : 0<x := by
    by_contra! z
    rw [show x=0 by omega] at bad
    have bound : 0≤distance s q C t := by
      have := h.pos
      have := h.epos
      unfold distance
      positivity
    simp [block] at bad
    omega
  obtain ⟨N,v⟩ := h.sublinear.small_average xp
  obtain ⟨k,big,e⟩ := tail t ht (N+1)
  obtain ⟨n,fits,small⟩ := v k (by omega)
  have tr := fun y lo hi => h.transfer (t:=t) hr nc xp (show 0<k by omega)
    (y:=y) lo hi (ok t k e)
  exact (not_lt_of_ge (small_value D _ _ fits tr small)) bad

theorem Law.no_colors (h : Law s p q C D) (u : Unbounded D) (den : 2≤q) (hr : 1<r) :
    ¬Colored r D := by
  by_cases c : Common r s
  · obtain ⟨a,b,hb,e⟩ := c
    exact h.common u den e hb
  exact h.independent u hr c

end Greedy.Drift
