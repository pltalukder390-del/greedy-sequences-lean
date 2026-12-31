module

public import FollowUp.BinaryRules

/-!
# A direct proof for the class 28 modulo 32

Both sources of a hole at 4x+2 cannot fire together. Multiples of
four, when missing, are isolated. Together these facts close the descent.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary
open Several ShortGaps

variable {a : ℕ → ℤ} {x : ℤ}

/-- This includes observation 9.8(b) with x = 4j+3. -/
theorem exclusive (h : Process a) (x : ℤ) :
    ¬ (Isolated a x ∧ Isolated a (2*x+1)) := by
  rintro ⟨u,v⟩
  have := v.1
  rw [add_sub_cancel_right] at this
  exact h.omit s_rule.forward ((S_even h x).mpr u) this

theorem unique_even (h : Process a) (x : ℤ) :
    ¬ (Output S a (2*x) ∧ Output T a (2*x)) := by
  rintro ⟨s,t⟩
  by_cases e : x%2 = 0
  · rw [show 2*x=4*(x/2) by omega] at t
    exact T_zero h _ t
  rw [show 2*x=4*(x/2)+2 by omega] at t
  have p := (S_even h x).mp s
  exact exclusive h (x/2) ⟨(T_two h _).mp t,by rwa [show 2*(x/2)+1=x by omega]⟩

theorem t_side (h : Process a) (x : ℤ)
    (v : Output T a (4*x-1) ∨ Output T a (4*x+1)) : ¬ Occurs a (2*x-1) := by
  apply h.omit s_rule.forward
  rcases v with ⟨i,e⟩|⟨i,e⟩ <;> rw [valT] at e <;>
    have := gapST h i <;> have := h.inc (show i < i+1 by omega) <;>
    exact ⟨i,by rw [valS]; omega⟩

theorem four_isolated (h : Process a) (p : 0 < x) (no : ¬ Occurs a (4*x)) :
    Isolated a (4*x) := by
  obtain ⟨l,c,r⟩ := (miss_four h p).mp no
  refine ⟨?_,no,?_⟩
  · by_contra b
    rcases (miss h (by omega)).mp b with u|v
    · rw [show 4*x-1=2*(2*x-1)+1 by omega,S_odd h (by omega),sub_add_cancel] at u
      exact c (u.mp l)
    exact t_side h x (.inl v) l
  by_contra b
  rcases (miss h (by omega)).mp b with u|v
  · rw [show 4*x+1=2*(2*x)+1 by omega,S_odd h (by omega)] at u
    exact c (u.mpr r)
  exact t_side h x (.inr v) l

/-- If a hole at 4x+2 is isolated, the two outer bits at half-scale agree. -/
theorem outer_equal (h : Process a) (p : 0 < x) (iso : Isolated a (4*x+2)) :
    Occurs a (2*x) ↔ Occurs a (2*x+2) := by
  obtain ⟨l,_,r⟩ := iso
  rw [show 4*x+2-1=2*(2*x)+1 by omega] at l
  rw [show 4*x+2+1=2*(2*x+1)+1 by omega] at r
  have ne : ¬ (Occurs a (2*x) ↔ Occurs a (2*x+1)) :=
    fun z => h.omit s_rule.forward ((S_odd h (by omega)).mpr z) l
  have ne' : ¬ (Occurs a (2*x+1) ↔ Occurs a (2*x+2)) := by
    rw [show 2*x+2=2*x+1+1 by omega]
    exact fun z => h.omit s_rule.forward ((S_odd h (by omega)).mpr z) r
  tauto

/-- No isolated hole in the class 14 modulo 16, including the initial block. -/
theorem no_fourteen (h : Process a) (p : 0 < x) (mod : x%4=3) :
    ¬ Isolated a (4*x+2) := by
  intro iso
  have u : 0 < (x+1)/4 := by omega
  have w : 0 < (x+1)/2 := by omega
  have nx : x+1 = 4*((x+1)/4) := by omega
  rcases (miss_two h p.le).mp iso.2.1 with two|one
  · have next : Occurs a (x+1) := by
      by_contra no
      have y := (four_isolated h u (by rwa [← nx])).1
      rw [← nx,add_sub_cancel_right] at y
      rcases (miss h (by omega)).mp two.2.1 with s|t
      · exact no (((S_odd h p).mp s).mp y)
      rw [show 2*x+1=4*((x+1)/2)-1 by omega] at t
      exact t_side h _ (.inl t) (by rwa [show 2*((x+1)/2)-1=x by omega])
    have center : ¬ Occurs a x := by
      intro yes
      have := h.swap.omit t_rule.forward ((T_three h x).mpr ⟨yes,next⟩)
      exact this (by rw [show 4*x+3=4*x+2+1 by omega]; exact iso.2.2)
    have prev : Occurs a (x-1) := by
      by_contra no
      have := h.swap.omit t_rule.forward ((T_one h p).mpr ⟨no,center⟩)
      exact this (by rw [show 4*x+1=4*x+2-1 by omega]; exact iso.1)
    exact exclusive h x ⟨⟨prev,center,next⟩,two⟩
  have no := h.omit s_rule.forward ((S_even h x).mpr one)
  have other := mt (outer_equal h p iso).mpr no
  rw [show 2*x+2=4*((x+1)/2) by omega] at other
  have missing := ((miss_four h w).mp other).2.1
  exact missing (by rw [show 2*((x+1)/2)=x+1 by omega]; exact one.2.2)

theorem twenty_eight (h : Process a) (q : ℕ) : Occurs a (32*(q:ℤ)+28) := by
  by_contra miss28
  rw [show 32*(q:ℤ)+28=4*(8*q+7) by omega] at miss28
  have iso := (miss_four h (by omega)).mp miss28
  rw [show 2*(8*(q:ℤ)+7)=4*(4*q+3)+2 by omega] at iso
  exact no_fourteen h (by omega) (by omega) iso

end Greedy.Binary
