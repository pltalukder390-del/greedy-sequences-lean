module

public import FollowUp.SaturationTotal

/-!
# Sliding saturated windows give exact spacing throughout the interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

variable {F : Form} {L : List Form} {a : ℕ → ℤ} {x y z t M s : ℤ}

theorem Covered.sub (w : Covered L a x y) {b c : ℤ} (l : x ≤ b) (r : c ≤ y) :
    Covered L a b c := fun v h g => w v (l.trans h) (g.trans_le r)

theorem align_start (m : 0 < M) (p : 0 < s) (long : M+s-1 ≤ y-x)
    (lo : x ≤ t) (hi : t+s ≤ y) :
    ∃ b, x ≤ b ∧ b+M ≤ y ∧ b ≤ t ∧ t < b+M ∧ s ∣ t-b := by
  by_cases e : t ≤ y-M
  · exact ⟨t,lo,by omega,le_rfl,by omega,by simp⟩
  let v := y-M-t
  have u : 0 ≤ v%s := Int.emod_nonneg _ p.ne'
  have q : v%s < s := Int.emod_lt_of_pos _ p
  refine ⟨y-M-v%s,by omega,by omega,by omega,by omega,?_⟩
  refine ⟨-(v/s),?_⟩
  rw [mul_neg]
  have h := Int.emod_add_mul_ediv v s
  unfold v at *
  omega

theorem Critical.dense (c : Critical L M) (inc : StrictMono a)
    (w : Covered L a x y) (f : F ∈ L) (long : M+F.slope-1 ≤ y-x)
    (lo : x ≤ t) (hi : t+F.slope ≤ y) :
    ∃ z, t ≤ z ∧ z < t+F.slope ∧ Output F a z := by
  obtain ⟨p,d⟩ := c.rules F f
  have := p.large
  obtain ⟨b,l,r,u,v,step⟩ := align_start c.pos (by omega) long lo hi
  have e := c.full inc (w.sub l r) f
  rw [← portion_mul c.pos p d] at v
  apply block_hit p inc (portion M F) _ u v step
  rwa [portion_mul c.pos p d]

theorem Critical.next (c : Critical L M) (inc : StrictMono a)
    (w : Covered L a x y) (f : F ∈ L) (long : M+F.slope-1 ≤ y-x)
    (z0 : Output F a z) (lo : x ≤ z) (hi : z+F.slope < y) :
    Output F a (z+F.slope) := by
  obtain ⟨p,d⟩ := c.rules F f
  obtain ⟨t,l,r,e⟩ := c.dense inc w f long (t := z+1) (by omega) (by omega)
  have := separation p inc z0 e (by omega)
  rwa [show z+F.slope=t by omega]

theorem Critical.advance (c : Critical L M) (inc : StrictMono a)
    (w : Covered L a x y) (f : F ∈ L) (long : M+F.slope-1 ≤ y-x)
    {i : ℕ} (lo : x ≤ F.value a i) (hi : F.value a i+F.slope < y) :
    F.value a (i+1) = F.value a i+F.slope ∧ a (i+1) = a i+1 := by
  have p := (c.rules F f).1
  obtain ⟨j,e⟩ := c.next inc w f long ⟨i,rfl⟩ lo hi
  have := p.large
  have u : j = i+1 := narrow_next p inc (by omega) (by omega)
  rw [u] at e
  exact ⟨e,tight_first p inc e⟩

end Greedy.Saturation
