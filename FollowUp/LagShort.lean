module

public import FollowUp.LagFrame

/-!
# A three-site transition strictly below the critical lag
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

def parity (e : Bool) : ℕ := if e then 1 else 0

def coreStep (e : Bool) (t k j : ℕ) (l r : Bool) : Frame :=
  let c := !((l && decide (j ≤ k)) || (r && decide (t ≤ j+k+parity e)))
  let s := (l && decide (j < k+parity e)) || (r && decide (t ≤ j+k))
  let u := (l && decide (j < k)) || (r && decide (t ≤ j+k+1))
  core (l && decide (j=0)) (if e then s else c) (if e then c else s) (if e then u else !u)

def firstCore (e : Bool) (k j : ℕ) : Frame :=
  if j=0 then initial else
  if e then core false false (decide (k < j)) false
  else core false (decide (k < j)) false (decide (k ≤ j))

variable {t d k j : ℕ} {y : ℤ} {a : ℕ → ℤ} {q : Box}

theorem Band.local_pair (b : Band t a y q) {l u : ℤ} (lo : y-t<l) (hi : u<y+2*t) :
    Any a l u ↔ (q.left=true ∧ l ≤ y ∧ y ≤ u) ∨ (q.right=true ∧ l ≤ y+t ∧ y+t ≤ u) := by
  rw [b.some (by omega) (by omega)]
  grind

theorem Band.short_even (b : Band t a y q) (p : Law t t d a) (hk : k<t)
    (dk : d=2*k) (r : j<t) :
    view a t false (y+j) = coreStep false t k j q.left q.right := by
  have ek : (d:ℤ)=2*k := by omega
  have big := b.large
  have hd := p.lag
  simp only [view,coreStep,parity,core,Bool.false_and,ite_false,Bool.false_eq_true,
    Frame.mk.injEq,true_and,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Bool.eq_iff_iff.mpr
  · rw [bit_eq,b.site (by omega) (by omega)]
    simp
  · rw [bit_eq,p.even0 (by omega) ek (by omega),Clean,b.local_pair (by omega) (by omega)]
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp,
      decide_eq_false_iff_not]
    grind
  · rw [bit_eq,p.even1 (by omega) ek (by omega),p.simple (by omega),
      b.local_pair (by omega) (by omega)]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    grind
  · rw [bit_eq,p.even0 (by omega) ek (by omega),Clean,b.local_pair (by omega) (by omega)]
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp,
      decide_eq_false_iff_not]
    grind

theorem Band.short_odd (b : Band t a y q) (p : Law t t d a) (hk : k<t)
    (dk : d=2*k+1) (r : j<t) :
    view a t false (y+j) = coreStep true t k j q.left q.right := by
  have ek : (d:ℤ)=2*k+1 := by omega
  have big := b.large
  simp only [view,coreStep,parity,core,Bool.false_and,ite_true,
    Frame.mk.injEq,true_and,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Bool.eq_iff_iff.mpr
  · rw [bit_eq,b.site (by omega) (by omega)]
    simp
  · rw [bit_eq,p.odd0 (by omega) ek (by omega),p.simple (by omega),
      b.local_pair (by omega) (by omega)]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    grind
  · rw [bit_eq,p.odd1 (by omega) ek (by omega),Clean,b.local_pair (by omega) (by omega)]
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff,Bool.and_eq_false_imp,
      decide_eq_false_iff_not]
    grind
  · rw [bit_eq,p.odd0 (by omega) ek (by omega),p.simple (by omega),
      b.local_pair (by omega) (by omega)]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    grind

theorem Law.short_origin (p : Law t t d a) (pt : 2 ≤ t) (pk : 1 ≤ k) (hk : k<t)
    {e : Bool} (dk : d=2*k+parity e) (r : j<2*t) : key a t false j = firstCore e k j := by
  by_cases z : j=0
  · simp [key,firstCore,z]
  have h : (d:ℤ)=2*k ∨ (d:ℤ)=2*k+1 := by cases e <;> simp [parity] at dk <;> omega
  have low : 2 ≤ d := by omega
  have high : d < 2*t := by omega
  have m : Occurs a j := p.start pt low (by omega) (by omega)
  obtain ⟨c,s,f,_⟩ := p.at_origin pt low high.le (m := j) (by omega) (by omega) h
  obtain ⟨g,_,w,_⟩ := p.at_origin pt low high.le (m := j+1) (by omega) (by omega) h
  cases e
  · have ek : (d:ℤ)=2*k := by simp [parity] at dk; omega
    simp only [key,firstCore,ite_eq_right z,view,core,Bool.false_and,Bool.false_eq_true,
      ite_false,Frame.mk.injEq,true_and,and_true]
    refine ⟨?_,?_,?_,?_⟩ <;> apply Bool.eq_iff_iff.mpr
    · simp [Hole,m]
    · rw [bit_eq,p.even0 high.le ek (by omega),c]; simp [high.ne]
    · rw [bit_eq,p.even1 high.le ek (by omega)]; simp [s]
    · rw [bit_eq,p.even0 high.le ek (by omega),g]; simp [high.ne]; omega
  · have ek : (d:ℤ)=2*k+1 := by simp [parity] at dk; omega
    simp only [key,firstCore,ite_eq_right z,view,core,Bool.false_and,
      ite_true,Frame.mk.injEq,true_and,and_true]
    refine ⟨?_,?_,?_,?_⟩ <;> apply Bool.eq_iff_iff.mpr
    · simp [Hole,m]
    · rw [bit_eq,p.odd0 high ek (by omega)]; simp [f]
    · rw [bit_eq,p.odd1 high ek (by omega),c]; simp
    · rw [bit_eq,p.odd0 high ek (by omega)]; simp [w]

def shortStep (e : Bool) (t k : ℕ) (f : Frame) (side : Bool) (j : ℕ) : Frame :=
  let q := f.half side
  if f.start then firstCore e k (shift t side+j) else coreStep e t k j q.left q.right

theorem Law.short_trans (p : Law t t d a) (pk : 1 ≤ k) (hk : k<t)
    {e : Bool} (dk : d=2*k+parity e) (n : ℕ) (side : Bool) (r : j<t) :
    key a t false (2*t*n+(shift t side+j)) =
    shortStep e t k (key a t false n) side j := by
  have pt : 2 ≤ t := by omega
  by_cases z : n=0
  · subst n
    have h := p.short_origin pt pk hk dk (j := shift t side+j) (by have := shift_le t side; omega)
    simpa [shortStep,key,Lag.initial] using h
  have big : 0 < 2*t*n := Nat.mul_pos (by omega) (by omega)
  have b := p.half_band pt (show 0 < n by omega) side
  obtain ⟨l,u⟩ := half_core a t n side
  simp only [shortStep,key,ite_eq_right z,ite_eq_right (show 2*t*n+(shift t side+j) ≠ 0 by omega)]
  rw [child_cast]
  change view _ _ _ _ = coreStep e t k j ((view a t false n).half side).left
    ((view a t false n).half side).right
  rw [l,u]
  cases e
  · exact b.short_even p hk (by simpa [parity] using dk) r
  · exact b.short_odd p hk dk r

end Greedy.Lag
