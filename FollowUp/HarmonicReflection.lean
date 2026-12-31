module

public import FollowUp.HarmonicImage

/-!
# Reading all pair sums by reflection and certifying a four-sum hole
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

theorem Stream.gap {a : Stream} {i j : ℕ} (l : a i < a j) (r : a j < a (i+1)) : False := by
  have p := a.inc.lt_iff_lt.mp l
  have q := a.inc.lt_iff_lt.mp r
  omega

/-- Two entries on opposite sides of a cut can coincide at the cut. -/
def straddles (U : Finset ℕ) (t : ℕ) : Prop :=
  (∃ x ∈ U, x ≤ t) ∧ ∃ y ∈ U, t ≤ y

instance (U : Finset ℕ) (t : ℕ) : Decidable (straddles U t) := by
  unfold straddles
  infer_instance

variable {a : Stream} {n w t j : ℕ}

theorem reflection (p : straddles (clip a n w) t) :
    sectionAt (localSums 2 (clip a n w)) t w = clip (a.series 2) (2*n+t) w := by
  obtain ⟨⟨x,hx,l⟩,⟨y,hy,u⟩⟩ := p
  obtain ⟨_,b,hb⟩ := mem_clip.mp hx
  obtain ⟨_,c,hc⟩ := mem_clip.mp hy
  ext z
  rw [mem_sectionAt,mem_clip,image_iff (by decide : 2 = 2 ∨ 2 = 3)]
  constructor
  · rintro ⟨h,i,_,_,e⟩
    exact ⟨h,i,by omega⟩
  · rintro ⟨h,i,e⟩
    refine ⟨h,i,?_,?_,by omega⟩
    · rw [a.pair] at e
      by_contra! bad
      exact Stream.gap (i := i) (j := b) (a := a) (by omega) (by omega)
    · rw [a.pair] at e
      rw [show (2:ℕ)-1=1 by rfl]
      by_contra! bad
      exact Stream.gap (i := i) (j := c) (a := a) (by omega) (by omega)

/-- A local report stores two pair sums and the left end of the output
window, all as offsets. -/
abbrev Report := (ℕ × ℕ) × ℕ

def total (p : Report) : ℕ := p.1.1 + p.1.2

def place (p : Report) : ℕ := total p - p.2

def reports (w : ℕ) (U V : Finset ℕ) : Finset Report :=
  ((spans 3 V) ×ˢ range w).filter (fun p =>
    p.2 ≤ total p ∧ place p < w ∧ total p ∉ localSums 2 U ∧
    straddles U p.2 ∧ (p.1.1 = 0 ∨ ∀ x ∈ U, x = 0 ∨ p.2 ≤ x))

theorem mem_reports {p : Report} {U V : Finset ℕ} :
    p ∈ reports w U V ↔ p.1 ∈ spans 3 V ∧ p.2 < w ∧
      p.2 ≤ total p ∧ place p < w ∧ total p ∉ localSums 2 U ∧
      straddles U p.2 ∧ (p.1.1 = 0 ∨ ∀ x ∈ U, x = 0 ∨ p.2 ≤ x) := by
  simp only [reports,mem_filter,mem_product,mem_range,and_assoc]

noncomputable def events (a : Stream) (n w : ℕ) : Finset Report :=
  reports w (clip a n w) (clip (a.series 2) n w)

def target (n : ℕ) (p : Report) : ℕ := 2*n+p.2

variable {p : Report}

theorem four_read (h : p ∈ events a n w) :
    ∃ i, a.series 2 i = n+p.1.1 ∧ a.series 2 (i+2) = n+p.1.2 ∧
      a i + a (i+1) + a (i+2) + a (i+3) = target n p + place p := by
  obtain ⟨s,_,l,_⟩ := mem_reports.mp h
  obtain ⟨i,e,f,_⟩ := read_span s
  rw [show (3:ℕ)-1=2 by rfl] at f
  refine ⟨i,e,f,?_⟩
  rw [a.pair] at e
  rw [a.pair,show i+2+1=i+3 by rfl] at f
  rw [add_assoc (a i + a (i+1)),e,f]
  unfold place target
  rw [add_assoc (2*n),Nat.add_sub_of_le l,two_mul,total]
  ac_rfl

theorem report_empty (free : a.Free) (h : p ∈ events a n w) :
    place p ∉ clip a (target n p) w ∧ place p ∉ clip (a.series 2) (target n p) w := by
  obtain ⟨_,_,l,_,miss,cut,_⟩ := mem_reports.mp h
  constructor
  · obtain ⟨i,_,_,q⟩ := four_read h
    intro hp
    exact free.four i (q.symm ▸ (mem_clip.mp hp).2)
  · unfold target
    rw [← reflection cut,mem_sectionAt]
    intro hp
    exact miss ((show p.2 + place p = total p by unfold place; omega) ▸ hp.2)

def fours (a : Stream) (i : ℕ) := a i + a (i+1) + a (i+2) + a (i+3)

theorem four_mono (a : Stream) : StrictMono (fours a) := by
  intro i j h
  have h₁ := a.inc h
  have h₂ := a.inc (show i+1 < j+1 by omega)
  have h₃ := a.inc (show i+2 < j+2 by omega)
  have h₄ := a.inc (show i+3 < j+3 by omega)
  unfold fours
  omega

variable {m : ℕ} {q : Report}

/-- If the later source origin were valid, it would supply a forbidden
interior entry in the earlier source interval. -/
theorem first_cut (h : p ∈ events a n w) (g : q ∈ events a m w)
    (v : n+p.1.1 = m+q.1.1) (y : target n p = target m q) : m ≤ n := by
  by_contra! lt
  obtain ⟨_,_,_,_,_,_,c⟩ := mem_reports.mp h
  obtain ⟨_,_,_,_,_,⟨⟨x,hx,l⟩,_⟩,_⟩ := mem_reports.mp g
  obtain ⟨_,i,hi⟩ := mem_clip.mp hx
  have u := (mem_reports.mp h).2.1
  unfold target at y
  have hy : m+x-n ∈ clip a n w := mem_clip.mpr ⟨by omega,i,by omega⟩
  rcases c with e|e
  · omega
  · have := e _ hy
    omega

theorem event_injective (h : p ∈ events a n w) (g : q ∈ events a m w)
    (y : target n p = target m q) (j : place p = place q) : n=m ∧ p=q := by
  obtain ⟨i,hi,hi',u⟩ := four_read h
  obtain ⟨l,hl,hl',v⟩ := four_read g
  have eq : i=l := (four_mono a).injective (u.trans ((congrArg₂ (· + ·) y j).trans v.symm))
  subst l
  have x := hi.symm.trans hl
  have r := hi'.symm.trans hl'
  have e := Nat.le_antisymm (first_cut g h x.symm y.symm) (first_cut h g x y)
  subst m
  unfold target at y
  exact ⟨rfl,Prod.ext (Prod.ext (Nat.add_left_cancel x)
    (Nat.add_left_cancel r)) (Nat.add_left_cancel y)⟩

end Greedy.Harmonic
