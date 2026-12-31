module

public import FollowUp.HarmonicClip
public import Mathlib.Data.Finset.Max

/-!
# The first visible sum and the prefix it determines
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic
open Finset

/-- Output offsets in a window starting at t. -/
def sectionAt (S : Finset ℕ) (t w : ℕ) : Finset ℕ :=
  (range w).filter fun x => t+x ∈ S

theorem mem_sectionAt {S : Finset ℕ} {t w x : ℕ} :
    x ∈ sectionAt S t w ↔ x < w ∧ t+x ∈ S := by simp [sectionAt]

variable {a : Stream} {n w k t i : ℕ}

theorem image_iff (hk : k = 2 ∨ k = 3) :
    t ∈ localSums k (clip a n w) ↔
      ∃ i, n ≤ a i ∧ a (i+(k-1)) < n+w ∧ a.series k i = k*n+t := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,p,rfl⟩ := mem_image.mp h
    obtain ⟨i,l,r,b⟩ := read_span p
    exact ⟨i,by omega,by omega,(amount hk l r b).symm⟩
  · rintro ⟨i,l,r,e⟩
    have d := a.inc.monotone (show i ≤ i+(k-1) by omega)
    let x := a i - n
    let y := a (i+(k-1)) - n
    have hx : a i = n+x := by unfold x; omega
    have hy : a (i+(k-1)) = n+y := by unfold y; omega
    have ly : y < w := by omega
    exact mem_image.mpr ⟨(x,y),write_span (by omega) hx hy ly,
      Nat.add_left_cancel ((amount hk hx hy ly).trans e)⟩

theorem first_image (hk : k = 2 ∨ k = 3) (ha : a i = n)
    (ne : (localSums k (clip a n w)).Nonempty) :
    a.series k i = k*n + (localSums k (clip a n w)).min' ne := by
  let S := localSums k (clip a n w)
  obtain ⟨j,l,r,e⟩ := (image_iff hk).mp (S.min'_mem ne)
  have ij := a.inc.le_iff_le.mp (ha.trans_le l)
  have u := a.inc.monotone (Nat.add_le_add_right ij (k-1))
  have l₀ := (a.between hk i).1
  rw [ha] at l₀
  have mem : a.series k i - k*n ∈ S :=
    (image_iff hk).mpr ⟨i,ha.ge,u.trans_lt r,by omega⟩
  have upper := S.min'_le _ mem
  have lower := (a.series k).inc.monotone ij
  change a.series k i = k*n + S.min' ne
  omega

theorem missing_image (hk : k = 2 ∨ k = 3) (ha : a i = n)
    (empty : ¬ (localSums k (clip a n w)).Nonempty) :
    n+w ≤ a (i+(k-1)) := by
  by_contra! lt
  have h := (a.between hk i).1
  rw [ha] at h
  exact empty ⟨a.series k i - k*n,(image_iff hk).mpr ⟨i,ha.ge,lt,by omega⟩⟩

theorem isolated (hk : k = 2 ∨ k = 3) (pw : 0 < w)
    (large : a i+w ≤ a (i+(k-1))) :
    clip (a.series k) (a.series k i) w = {0} := by
  ext x
  rw [mem_singleton,mem_clip]
  constructor
  · rintro ⟨lt,j,h⟩
    have le := (a.series k).inc.le_iff_le.mp (show a.series k i ≤ a.series k j by omega)
    rcases le.eq_or_lt with e|e
    · subst j
      omega
    have u := a.span hk e
    have q := a.inc.monotone (Nat.add_le_add_right le (k-1))
    omega
  · rintro rfl
    exact ⟨pw,i,by omega⟩

theorem exact_image (hk : k = 2 ∨ k = 3) (ha : a i = n)
    (first : a.series k i = k*n+t) (mem : t ∈ localSums k (clip a n w)) :
    sectionAt (localSums k (clip a n w)) t w = clip (a.series k) (a.series k i) w := by
  ext x
  rw [mem_sectionAt,mem_clip,image_iff hk]
  constructor
  · rintro ⟨h,j,_,_,p⟩
    exact ⟨h,j,by omega⟩
  · rintro ⟨h,j,p⟩
    have le := (a.series k).inc.le_iff_le.mp (show a.series k i ≤ a.series k j by omega)
    refine ⟨h,j,ha.ge.trans (a.inc.monotone le),?_,by omega⟩
    rcases le.eq_or_lt with e|e
    · obtain ⟨r,_,u,q⟩ := (image_iff hk).mp mem
      have d := (a.series k).inc.injective (q.trans first.symm)
      rwa [← e,← d]
    have b := a.span hk e
    omega

end Greedy.Harmonic
