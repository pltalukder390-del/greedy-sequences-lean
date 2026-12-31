module

public import FollowUp.HarmonicTable

/-!
# Applying the local inequalities to an actual stream
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

variable {a : Stream} {n w k : ℕ} {d : Sheet} {b : Margin}

theorem real_word (hf : a.Free) (hk : k = 2 ∨ k = 3) (n w : ℕ) :
    allowed w k (clip a n w) (clip (a.series k) n w) := by
  refine ⟨clip_sub _ _ _,clip_sub _ _ _,disjoint_left.mpr ?_,?_⟩
  · intro z hz h
    obtain ⟨_,i,hi⟩ := mem_clip.mp h
    exact hf.short k hk i (hi.symm ▸ (mem_clip.mp hz).2)
  · intro x hx y hy h
    obtain ⟨_,i,hi⟩ := mem_clip.mp hx
    obtain ⟨_,j,hj⟩ := mem_clip.mp hy
    have e := (a.series k).inc.lt_iff_lt.mp (show a.series k i < a.series k j by omega)
    have := a.separated hk e
    omega

theorem actual (ok : Sound d b) (hf : a.Free) (hk : k = 2 ∨ k = 3) (n : ℕ) :
    checks d b k (n%d.m) (clip a n d.w) (clip (a.series k) n d.w) :=
  ok.test k hk _ (Nat.mod_lt n ok.phases) _ _ (real_word hf hk n _)

theorem next_view (a : Stream) (n w : ℕ) :
    post w (clip a n w) = pref w (clip a (n+1) w) := by
  ext x
  simp only [post,pref,mem_filter,mem_sectionAt,mem_clip]
  rw [Nat.add_assoc n 1 x]
  constructor
  · rintro ⟨h,t,v⟩
    exact ⟨⟨by omega,v⟩,by omega⟩
  · rintro ⟨⟨h,v⟩,t⟩
    exact ⟨by omega,by omega,v⟩

theorem origin_mod (c n t m : ℕ) :
    (c*(n%m)+t)%m = (c*n+t)%m := by
  rw [Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod]

namespace Sheet

noncomputable section

variable (d : Sheet) (a : Stream)

def view (k n : ℕ) := d.edge k (n%d.m) (clip a n d.w) (clip (a.series k) n d.w)
def incoming (k n : ℕ) := d.receive k (n%d.m) (clip (a.series k) n d.w)
def outgoing (k n : ℕ) := d.send k (n%d.m) (clip a n d.w)
def available (n j : ℕ) :=
  d.hole (n%d.m) (clip a n d.w) (clip (a.series 2) n d.w) j
def room (n : ℕ) := d.capacity (n%d.m) (clip a n d.w) (clip (a.series 2) n d.w)
def demand (n : ℕ) := d.charge (n%d.m) (clip a n d.w) (clip (a.series 2) n d.w)
def point (k n : ℕ) := d.score k (n%d.m) (clip a n d.w) (clip (a.series k) n d.w)

theorem view_next (k n : ℕ) :
    d.leave k (n%d.m) (clip a n d.w) (clip (a.series k) n d.w) =
      d.view a k (n+1) := by
  rw [leave,view,edge,next_view,next_view,Nat.mod_add_mod]

end
end Sheet

theorem precise_value (hf : a.Free) {p : Report} (h : p ∈ events a n d.w) :
    d.value (n%d.m) (clip a n d.w) p = d.available a (target n p) (place p) := by
  obtain ⟨_,_,_,_,_,cut,_⟩ := mem_reports.mp h
  obtain ⟨l,r⟩ := report_empty hf h
  rw [Sheet.value,origin_mod,reflection cut,Sheet.available,Sheet.hole,ite_eq_right (not_or.mpr ⟨l,r⟩)]
  rfl

theorem transmitted (ok : Sound d b) (a : Stream) (hk : k = 2 ∨ k = 3) (i : ℕ) :
    d.outgoing a k (a i) ≤ d.incoming a k (a.series k i) := by
  unfold Sheet.outgoing Sheet.incoming Sheet.send Sheet.receive
  rw [ite_eq_left ((zero_clip ok.width).mpr ⟨i,rfl⟩),
    ite_eq_left ((zero_clip ok.width).mpr ⟨i,rfl⟩)]
  dsimp only
  split
  · next ne =>
      have e := first_image hk (show a i = a i from rfl) ne
      rw [origin_mod,exact_image hk rfl e (min'_mem _ ne),← e]
  · next no =>
      rw [isolated hk ok.width (missing_image hk rfl no)]
      exact ok.single k hk _ (Nat.mod_lt _ ok.phases)

end Greedy.Harmonic
