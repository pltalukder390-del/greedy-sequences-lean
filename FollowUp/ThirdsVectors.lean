module

public import FollowUp.ThirdsGrid

/-!
# Coverage of the lists of vectors

The Lean structure stores a function on all naturals. Entries at and
beyond d in that function are irrelevant, because the last coefficient
is stored separately. We compare only the finite vectors.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several Finset

structure Same (F G : Form) : Prop where
  degree : F.d = G.d
  coeff : ∀ i < F.d, F.c i = G.c i
  last : F.last = G.last

variable {F G H I : Form} {a : ℕ → ℤ} {d e i j k : ℕ} {L : List ℕ}

theorem Same.slope (h : Same F G) : F.slope = G.slope := by
  unfold Form.slope
  rw [← h.degree,h.last]
  exact congrArg (· + G.last) (sum_congr rfl fun i hi => h.coeff i (mem_range.mp hi))

theorem Same.trial (h : Same F G) (a : ℕ → ℤ) (j : ℕ) (x : ℤ) :
    F.trial a j x = G.trial a j x := by
  unfold Form.trial
  rw [← h.degree,h.last]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h.coeff i (mem_range.mp hi)]

theorem Same.allowed (h : Same F G) (a : ℕ → ℤ) (i : ℕ) (x : ℤ) :
    Allowed F a i x ↔ Allowed G a i x := by
  simp only [Allowed,Form.Legal,Form.value,h.trial,h.degree]

theorem Same.run (f : Same F H) (g : Same G I) : Run F G a ↔ Run H I a := by
  constructor
  · intro h
    refine ⟨h.first,h.inc,?_,?_⟩
    · intro n hn
      rw [← f.allowed,← g.allowed]
      exact h.accepts n hn
    exact fun i x hx u v => h.least i x hx ((f.allowed ..).mpr u) ((g.allowed ..).mpr v)
  intro h
  refine ⟨h.first,h.inc,?_,?_⟩
  · intro n hn
    rw [f.allowed,g.allowed]
    exact h.accepts n hn
  exact fun i x hx u v => h.least i x hx ((f.allowed ..).mp u) ((g.allowed ..).mp v)

def listing (b : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => List.replicate (b n) n ++ listing b n

theorem listing_count (b : ℕ → ℕ) (m i : ℕ) :
    (listing b m).count i = if i < m then b i else 0 := by
  induction m with
  | zero => simp [listing]
  | succ n ih =>
    rw [listing,List.count_append,List.count_replicate,ih]
    by_cases e : n=i
    · simp [e]
    simp only [beq_iff_eq,ite_eq_right e,zero_add]
    split_ifs <;> omega

theorem vectors (f : Rule F) (head : 0 < F.c 0) :
    ∃ L : List ℕ, (∀ i ∈ L, i ≤ F.d) ∧ Same F (marks F.d L) ∧
      F.slope = 2 + (L.length : ℤ) := by
  let b (i : ℕ) := if i=F.d then (F.last-1).toNat
    else (F.c i - if i=0 then 1 else 0).toNat
  let l := listing b (F.d+1)
  have hl : ∀ i ∈ l, i ≤ F.d := by
    intro i hi
    have := List.count_pos_iff.mpr hi
    unfold l at this
    rw [listing_count] at this
    split at this <;> omega
  have eq : Same F (marks F.d l) := by
    refine ⟨rfl,?_,?_⟩
    · intro i hi
      have := f.nonnegative i hi
      simp only [marks,l,listing_count,ite_eq_left (show i < F.d+1 by omega),b,ite_eq_right hi.ne]
      by_cases e : i=0
      · subst i; simp; omega
      simp [e]
      omega
    have := f.last
    simp [marks,l,listing_count,b]
    omega
  exact ⟨l,hl,eq,eq.slope.trans (marked_slope f.wide hl)⟩

theorem vector2 (f : Rule F) (head : 0 < F.c 0) (s : F.slope=2) :
    Same F (marks F.d []) := by
  obtain ⟨L,_,u,v⟩ := vectors f head
  rwa [List.length_eq_zero_iff.mp (show L.length=0 by omega)] at u

theorem vector3 (f : Rule F) (head : 0 < F.c 0) (s : F.slope=3) :
    ∃ j ≤ F.d, Same F (marks F.d [j]) := by
  obtain ⟨L,hl,u,v⟩ := vectors f head
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (show L.length=1 by omega)
  exact ⟨j,hl _ (by simp),u⟩

theorem vector4 (f : Rule F) (head : 0 < F.c 0) (s : F.slope=4) :
    ∃ j k, j ≤ k ∧ k ≤ F.d ∧ Same F (marks F.d [j,k]) := by
  obtain ⟨L,hl,u,v⟩ := vectors f head
  obtain ⟨j,k,rfl⟩ : ∃ j k : ℕ, L=[j,k] := by
    cases L with
    | nil => simp [s] at v
    | cons j l =>
      simp only [List.length_cons] at v
      obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp (show l.length=1 by omega)
      exact ⟨_,_,rfl⟩
  rcases le_total j k with h|h
  · exact ⟨j,k,h,hl _ (by simp),u⟩
  have perm := List.Perm.swap k j []
  refine ⟨k,j,h,hl _ (by simp),rfl,fun i hi => ?_,?_⟩
  · rw [u.coeff i hi]
    simp only [marks,perm.count_eq]
  rw [u.last]
  simp only [marks,perm.count_eq]

end Greedy.Thirds
