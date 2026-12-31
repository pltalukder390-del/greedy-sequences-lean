module

public import FollowUp.DefectCluster

/-!
# Fast positions with no two consecutive omissions
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

variable {a : ℕ → ℤ} {x y z : ℤ}

theorem sparse_three (inc : StrictMono a) (S : Finset ℤ) (f : ∀ t ∈ S, Fast a t)
    (step : ∀ u ∈ S, ∀ v ∈ S, u+2 ≤ v → u+1 ∈ S ∨ u+2 ∈ S)
    (b : x ∈ S) (c : y ∈ S) (d : z ∈ S) (l : x < y) (r : y < z) : False := by
  have next : ∀ u ∈ S, ∀ v ∈ S, u < v → ∃ w ∈ S, u < w ∧ w ≤ v ∧ w < u+3 := by
    intro u g v h e
    by_cases t : u+2 ≤ v
    · rcases step u g v h t with m|m
      · exact ⟨_,m,by omega⟩
      exact ⟨_,m,by omega⟩
    exact ⟨v,h,by omega⟩
  obtain ⟨u,g,s,t,e⟩ := next x b y c l
  obtain ⟨v,h,k,_,q⟩ := next u g z d (by omega)
  exact fast_three inc (f x b) (f u g) (f v h) s k e q

theorem sparse_two (inc : StrictMono a) (S : Finset ℤ) (f : ∀ t ∈ S, Fast a t)
    (step : ∀ u ∈ S, ∀ v ∈ S, u+2 ≤ v → u+1 ∈ S ∨ u+2 ∈ S) : S.card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,u,v,w,b,c,d⟩ := two_lt_card_iff.mp h
  have p : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S → x < y → y < z → False :=
    fun {_ _ _} => sparse_three inc S f step
  have e : i < j ∧ j < k ∨ i < k ∧ k < j ∨ j < i ∧ i < k ∨
      j < k ∧ k < i ∨ k < i ∧ i < j ∨ k < j ∧ j < i := by omega
  rcases e with ⟨s,t⟩|⟨s,t⟩|⟨s,t⟩|⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
  · exact p u v w s t
  · exact p u w v s t
  · exact p v u w s t
  · exact p v w u s t
  · exact p w u v s t
  exact p w v u s t

theorem no_fast_triple (inc : StrictMono a) (x : ℤ) :
    ¬ (Fast a x ∧ Fast a (x+1) ∧ Fast a (x+2)) := by
  rintro ⟨p,q,r⟩
  exact fast_three inc p q r (by omega) (by omega) (by omega) (by omega)

theorem same_slow {F : Form} (inc : StrictMono a) (p : Positive F) (l : 5 ≤ F.slope)
    (m : Output F a x) (n : Output F a y) (s : x < y+5) (t : y < x+5) : x = y := by
  rcases lt_trichotomy x y with b|b|b
  · have := separation p inc m n b; omega
  · exact b
  have := separation p inc n m b; omega

theorem four_excluded {F : Form} (inc : StrictMono a) (p : Positive F) (l : 5 ≤ F.slope)
    (w : ∀ t, x ≤ t → t < x+4 → Fast a t ∨ Output F a t) : False := by
  have e : ∀ z, x ≤ z → z < x+4 → Output F a z →
      ∀ t, x ≤ t → t < x+4 → t ≠ z → Fast a t := by
    intro z b c m t d f g
    exact (w t d f).resolve_right fun r => g (same_slow inc p l r m (by omega) (by omega))
  rcases w x le_rfl (by omega) with a0|h
  · rcases w (x+1) (by omega) (by omega) with a1|h
    · rcases w (x+2) (by omega) (by omega) with a2|h
      · exact no_fast_triple inc x ⟨a0,a1,a2⟩
      exact fast_three inc a0 a1 (e _ (by omega) (by omega) h (x+3) (by omega) (by omega)
        (by omega)) (by omega) (by omega) (by omega) (by omega)
    have f := e _ (by omega) (by omega) h
    exact fast_three inc a0 (f (x+2) (by omega) (by omega) (by omega))
      (f (x+3) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have f := e _ (by omega) (by omega) h
  apply no_fast_triple inc (x+1)
  exact ⟨f _ (by omega) (by omega) (by omega),f _ (by omega) (by omega) (by omega),
    f _ (by omega) (by omega) (by omega)⟩

end Greedy.Defect
