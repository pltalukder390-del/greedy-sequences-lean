module

public import FollowUp.SaturationPhase

/-!
# From an omitted residue to a uniform bound for actual greedy gaps
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def Uniform (L : List Form) (N : ℤ) : Prop :=
  ∀ a : ℕ → ℤ, StrictMono a → ∀ x y, Covered L a x y → y-x < N

def Missing (L : List Form) (t : ℤ) : Prop := ∀ F ∈ L, ¬ Class F t

variable {F : Form} {L : List Form} {a : ℕ → ℤ} {x y z M N : ℤ}

theorem missing_iff : ¬Complete L ↔ ∃ t, Missing L t := by
  simp [Complete,Missing]

theorem period_shift (m : 0 < M) (x z : ℤ) :
    ∃ t, x ≤ t ∧ t < x+M ∧ M ∣ z-t := by
  have v := Int.emod_nonneg (z-x) m.ne'
  have u := Int.emod_lt_of_pos (z-x) m
  refine ⟨x+(z-x)%M,by omega,by omega,(z-x)/M,?_⟩
  have := Int.emod_add_mul_ediv (z-x) M
  omega

theorem Critical.complete (c : Critical L M) (b : Spans L M N) (inc : StrictMono a)
    (w : Covered L a x y) (long : N ≤ y-x) : Complete L := by
  intro z
  obtain ⟨t,l,u,d⟩ := period_shift c.pos x z
  have h := b.1
  obtain ⟨F,f,v⟩ := w t l (by omega)
  have e := (c.aligned inc w f ((b.2 F f).extend long) l (by omega)).mp v
  refine ⟨F,f,?_⟩
  unfold Class
  rw [show z-offset F = (z-t)+(t-offset F) by omega]
  exact dvd_add (dvd_trans (c.rules F f).2 d) e

theorem Critical.uniform (c : Critical L M) (b : Spans L M N) (fail : ¬Complete L) :
    Uniform L N := by
  intro a inc x y w
  exact lt_of_not_ge fun long => fail (c.complete b inc w long)

theorem covered_gap (p : ∀ F ∈ L, Positive F) (r : Generates {F | F ∈ L} a) (i : ℕ) :
    Covered L a (a i+1) (a (i+1)) := by
  intro z l u
  by_contra bad
  apply u.not_ge
  apply r.least i z l
  intro F f
  exact ((Coincidence.positive_forward (p F f)).allowed r.inc r.pos l).mpr
    fun j _ e => bad ⟨F,f,j,e⟩

theorem Uniform.gap (u : Uniform L N) (p : ∀ F ∈ L, Positive F)
    (r : Generates {F | F ∈ L} a) (i : ℕ) : a (i+1)-a i ≤ N := by
  have := u _ r.inc _ _ (covered_gap p r i)
  omega

theorem Critical.bounded (c : Critical L M) (b : Spans L M N) (fail : ¬Complete L) :
    ∃! a, Generates {F | F ∈ L} a ∧ ∀ i, a (i+1)-a i ≤ N := by
  have p := fun F f => (c.rules F f).1
  have r := terms_valid p
  exact ⟨_,⟨r,(c.uniform b fail).gap p r⟩,fun _ t => t.1.unique r⟩

def extent (F : Form) (M : ℤ) : ℤ :=
  max (M+F.slope-1) (((F.d:ℤ)+1)*F.slope)

def limit (M : ℤ) : List Form → ℤ
  | [] => M
  | F :: L => max (extent F M) (limit M L)

theorem limit_ge (M : ℤ) (L : List Form) : M ≤ limit M L := by
  induction L with
  | nil => exact le_rfl
  | cons F L ih => exact ih.trans (le_max_right _ _)

theorem limit_rule (M : ℤ) (f : F ∈ L) : extent F M ≤ limit M L := by
  induction L with
  | nil => simp at f
  | cons G L ih =>
    rcases List.mem_cons.mp f with rfl|f
    · exact le_max_left _ _
    exact (ih f).trans (le_max_right _ _)

theorem Critical.spans (c : Critical L M) : Spans L M (limit M L) := by
  refine ⟨limit_ge _ _,?_⟩
  intro F f
  have h := limit_rule M f
  exact ⟨(le_max_left _ _).trans h,F.d,bridge_all (c.rules F f).1,(le_max_right _ _).trans h⟩

end Greedy.Saturation
