module

public import FollowUp.SpacingTree

/-!
# Existence and uniqueness for every finite family of nonnegative rules
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Spacing
open Finset Several Many

def Clear (L : List Form) (a : ℕ → ℤ) (n : ℕ) (x : ℤ) :=
  ∀ F ∈ L, ∀ j < n, j+F.d < n → F.value a j ≠ x

instance (L : List Form) (a : ℕ → ℤ) (n : ℕ) (x : ℤ) : Decidable (Clear L a n x) := by
  unfold Clear
  infer_instance

variable {L : List Form} {a b : ℕ → ℤ} {n i : ℕ} {x : ℤ}

theorem clear_iff : Clear L a n x ↔ ∀ F ∈ L, Fresh F a n x :=
  ⟨fun c F m j l => c F m j (by omega) l,fun f F m j _ l => f F m j l⟩

theorem Clear.transfer (c : Clear L a n x) (eq : ∀ j < n, a j = b j) :
    Clear L b n x :=
  clear_iff.mpr fun F m => (clear_iff.mp c F m).transfer eq

theorem Clear.allowed (c : Clear L a (i+1) x)
    (p : ∀ F ∈ L, Positive F) (inc : StrictMono a)
    (pos : ∀ j, 0 < a j) (l : a i < x) : ∀ F ∈ L, Allowed F a (i+1) x :=
  fun F m => ((Coincidence.positive_forward (p F m)).allowed inc pos l).mpr
    (clear_iff.mp c F m)

theorem large (L : List Form) (a : ℕ → ℤ) (i : ℕ) :
    ∃ B : ℤ, ∀ z > B, Clear L a (i+1) z := by
  induction L with
  | nil => exact ⟨0,fun _ _ => by simp [Clear]⟩
  | cons F L ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨k,_,hi⟩ := exists_max_image (range (i+1)) (F.value a) ⟨i,mem_range.mpr (by omega)⟩
    refine ⟨max b (F.value a k),?_⟩
    intro z lo G m j lj u
    rcases List.mem_cons.mp m with rfl|m
    · have := hi j (mem_range.mpr lj)
      omega
    exact hb z (by omega) G m j lj u

def Next (L : List Form) (a : ℕ → ℤ) (i t : ℕ) :=
  0 < t ∧ Clear L a (i+1) (a i+t)

theorem available (L : List Form) (a : ℕ → ℤ) (i : ℕ) : ∃ t, Next L a i t := by
  obtain ⟨B,h⟩ := large L a i
  exact ⟨(B-a i).toNat+1,by omega,h _ (by omega)⟩

noncomputable def choose (L : List Form) (a : ℕ → ℤ) (i : ℕ) : ℤ := by
  classical
  exact a i+↑(Nat.find (available L a i))

theorem choose_spec (L : List Form) (a : ℕ → ℤ) (i : ℕ) :
    a i < choose L a i ∧ Clear L a (i+1) (choose L a i) ∧
    ∀ z, a i < z → Clear L a (i+1) z → choose L a i ≤ z := by
  classical
  unfold choose
  have u := Nat.find_spec (available L a i)
  refine ⟨by have := u.1; omega,u.2,?_⟩
  intro z lo c
  have e : Next L a i (z-a i).toNat :=
    ⟨by omega,by rwa [show a i+↑(z-a i).toNat=z by omega]⟩
  have := Nat.find_min' (available L a i) e
  omega

noncomputable def stage (L : List Form) (n : ℕ) (old : ∀ j, j<n → ℤ) : ℤ :=
  match n with
  | 0 => 1
  | i+1 => choose L (fun j => if h : j<i+1 then old j h else 0) i

noncomputable def terms (L : List Form) : ℕ → ℤ :=
  Nat.strongRec (motive := fun _ => ℤ) (stage L)

theorem terms_step (L : List Form) (i : ℕ) :
    let a := terms L
    a i < a (i+1) ∧ Clear L a (i+1) (a (i+1)) ∧
    ∀ z, a i < z → Clear L a (i+1) z → a (i+1) ≤ z := by
  let a := terms L
  let b (j : ℕ) := if j<i+1 then a j else 0
  have e : a (i+1) = choose L b i := by
    unfold a terms
    rw [Nat.strongRec_eq]
    simp only [stage,b,a,terms,dite_eq_ite]
  have eq (j : ℕ) (l : j<i+1) : b j = a j := by unfold b; rw [ite_eq_left l]
  have spec := choose_spec L b i
  rw [eq i (by omega),← e] at spec
  exact ⟨spec.1,spec.2.1.transfer eq,fun z l c =>
    spec.2.2 z l (c.transfer (fun j lj => (eq j lj).symm))⟩

theorem terms_valid (p : ∀ F ∈ L, Positive F) :
    Generates {F | F ∈ L} (terms L) := by
  have first : terms L 0 = 1 := by unfold terms; rw [Nat.strongRec_eq]; rfl
  have inc : StrictMono (terms L) := strictMono_nat_of_lt_succ (fun i => (terms_step L i).1)
  have pos (j : ℕ) : 0 < terms L j :=
    lt_of_lt_of_le (by rw [first]; omega) (inc.monotone (Nat.zero_le j))
  refine ⟨first,inc,?_,?_⟩
  · intro n hn
    obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    exact (terms_step L i).2.1.allowed p inc pos (terms_step L i).1
  intro i z l ok
  exact (terms_step L i).2.2 z l (clear_iff.mpr fun F m =>
    ((Coincidence.positive_forward (p F m)).allowed inc pos l).mp (ok F m))

theorem unique_terms (p : ∀ F ∈ L, Positive F) :
    ∃! a, Generates {F | F ∈ L} a :=
  ⟨_,terms_valid p,fun _ r => r.unique (terms_valid p)⟩

end Greedy.Spacing
