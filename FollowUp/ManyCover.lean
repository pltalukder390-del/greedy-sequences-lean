module

public import FollowUp.ManySigns

/-!
# A coverage criterion for one nonnegative rule and any number of forward rules
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Many
open Finset Several Mirror Coincidence Twelve

variable {a : ℕ → ℤ} {P Q : Form} {h z : ℤ} {T : Set ℤ}

def Hit (a : ℕ → ℤ) (T : Set ℤ) (z : ℤ) := ∃ h ∈ T, ∃ i, mark a h i = z

def Covered (P : Form) (T : Set ℤ) (a : ℕ → ℤ) :=
  ∀ z, 0 < z → ¬ Occurs a z → Output P a z ∨ Hit a T z

theorem member_iff (up : ∀ t ∈ T, 0 < t) :
    Q ∈ signedSet T ↔ ∃ h ∈ T, ∃ e : 0 < h, Q = front h e := by
  constructor
  · rintro ⟨h,m,e,rfl⟩
    have pos := up h m
    refine ⟨h,m,pos,?_⟩
    simp [signed,pos]
  rintro ⟨h,m,e,rfl⟩
  exact ⟨h,m,by unfold Proper; omega,by simp [signed,e]⟩

theorem signed_allowed (up : ∀ t ∈ T, 0 < t) (inc : StrictMono a)
    {i : ℕ} (lo : a i < z) (none : ¬ Hit a T z) :
    ∀ Q ∈ signedSet T, Allowed Q a (i+1) z := by
  intro Q hq
  obtain ⟨h,m,e,rfl⟩ := (member_iff up).mp hq
  apply ((outward e).allowed inc lo).mpr
  intro j _ v
  apply none
  exact ⟨h,m,j,by rwa [mark,← front_value e]⟩

theorem Generates.bracket {R : Set Form} (g : Generates R a)
    (l : 0 < z) (nz : ¬ Occurs a z) : ∃ i, a i < z ∧ z < a (i+1) := by
  have bound (j : ℕ) : (j:ℤ) < a j := by
    induction j with
    | zero => rw [g.first]; decide
    | succ j ih =>
      have := g.inc (show j < j+1 by omega)
      omega
  have hex : ∃ i, z < a i := ⟨z.toNat,by have := bound z.toNat; omega⟩
  classical
  let j := Nat.find hex
  have hi : z < a j := Nat.find_spec hex
  have hj : 0 < j := g.inc.lt_iff_lt.mp (by rw [g.first]; omega)
  refine ⟨j-1,lt_of_le_of_ne (le_of_not_gt (Nat.find_min hex (show j-1 < j by omega)))
    (fun e => nz ⟨_,e⟩),?_⟩
  rwa [Nat.sub_add_cancel hj]

theorem Presents.covers (p : Positive P) (r : Presents P T a)
    (up : ∀ t ∈ T, 0 < t) : Covered P T a := by
  intro z l nz
  obtain ⟨i,lo,hi⟩ := r.2.bracket l nz
  by_contra! none
  apply hi.not_ge
  apply r.2.least i z lo
  intro Q hq
  rcases Set.mem_insert_iff.mp hq with rfl|m
  · exact ((positive_forward p).allowed r.2.inc r.2.pos lo).mpr
      fun j _ e => none.1 ⟨j,e⟩
  exact signed_allowed up r.2.inc lo none.2 _ m

theorem Presents.out (p : Positive P) (r : Presents P T a) (i : ℕ) :
    ¬ Occurs a (P.value a i) :=
  r.2.omit (Set.mem_insert _ _) p.wide i

theorem of_cover (p : Positive P) (up : ∀ t ∈ T, 0 < t) (start : a 0 = 1)
    (inc : StrictMono a) (out : ∀ i, ¬ Occurs a (P.value a i))
    (safe : ∀ t ∈ T, Safe a t) (cover : Covered P T a) : Presents P T a := by
  have pos (j : ℕ) : 0 < a j := lt_of_lt_of_le (by rw [start]; omega)
    (inc.monotone (Nat.zero_le j))
  refine ⟨fun h m => by have := up h m; unfold Proper; omega,start,inc,?_,?_⟩
  · intro n hn F mem
    obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    have lo := inc (show i < i+1 by omega)
    rcases Set.mem_insert_iff.mp mem with rfl|m
    · exact ((positive_forward p).allowed inc pos lo).mpr
        fun j _ e => out j ⟨_,e.symm⟩
    apply signed_allowed up inc lo _ _ m
    rintro ⟨t,ht,j,e⟩
    exact safe t ht j ⟨_,e.symm⟩
  intro i z l ok
  by_contra! hi
  have nz : ¬Occurs a z := by
    rintro ⟨j,rfl⟩
    have := inc.lt_iff_lt.mp l
    have := inc.lt_iff_lt.mp hi
    omega
  rcases cover z ((pos i).trans l) nz with ⟨j,rfl⟩|⟨t,m,j,rfl⟩
  · have lt : a (j+P.d) < P.value a j := p.above pos j (pos _)
    exact ((positive_forward p).allowed inc pos l).mp (ok P (Set.mem_insert _ _))
      j (inc.lt_iff_lt.mp (lt.trans hi)) rfl
  have d := up t m
  have mem : front t d ∈ insert P (signedSet T) :=
    Set.mem_insert_of_mem _ ((member_iff up).mpr ⟨t,m,d,rfl⟩)
  have lt : a (j+1) < mark a t j := by
    rw [mark]
    exact lt_add_of_pos_right _ (mul_pos d (sub_pos.mpr (inc (show j < j+1 by omega))))
  exact ((outward d).allowed inc l).mp (ok _ mem)
    j (inc.lt_iff_lt.mp (lt.trans hi)) (front_value d a j)

theorem Clean.up (c : Clean T) (h : ℤ) (m : h ∈ T) : 0 < h := (c h m).1

theorem Clean.safe (c : Clean T) (h : ℤ) (m : h ∈ T) : Safe nonet h :=
  safe9.mpr (c h m)

theorem Clean.mono (c : Clean T) {U : Set ℤ} (sub : U ⊆ T) : Clean U :=
  fun h m => c h (sub m)

end Greedy.Many
