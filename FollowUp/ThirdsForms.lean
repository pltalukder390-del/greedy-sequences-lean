module

public import FollowUp.ThirdsClassification

/-!
# Nonnegative forms as lists of positions

There is one compulsory unit at each endpoint. Each list entry adds one
more unit at the indicated index. Repeated entries give larger coefficients.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several Finset

def marks (d : ℕ) (extra : List ℕ) : Form where
  d := d
  c i := (if i=0 then 1 else 0) + (extra.count i : ℤ)
  last := 1 + (extra.count d : ℤ)
  last_ne := by omega

def score (F : Form) (w : ℕ → ℤ) : ℤ :=
  (∑ i ∈ range F.d, F.c i * w i) + F.last * w F.d

variable {d e j k : ℕ} {L : List ℕ}

theorem score_step (hj : j ≤ d) (w : ℕ → ℤ) :
    score (marks d (j::L)) w = score (marks d L) w + w j := by
  have add (i : ℕ) : ((j::L).count i : ℤ) =
      (L.count i : ℤ) + if j=i then 1 else 0 := by
    by_cases t : j=i <;> simp [t]
  unfold score
  simp only [marks,add,← add_assoc,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
    sum_ite_eq,mem_range]
  rcases hj.eq_or_lt with rfl|lt
  · simp [add_assoc]
  simp only [ite_eq_left lt,ite_eq_right lt.ne]
  ring

theorem marked_score (hd : 0 < d) (hl : ∀ i ∈ L, i ≤ d) (w : ℕ → ℤ) :
    score (marks d L) w = w 0 + w d + (L.map w).sum := by
  induction L with
  | nil => simp [score,marks,hd]
  | cons j L ih =>
    simp only [List.forall_mem_cons] at hl
    rw [score_step hl.1,ih hl.2,List.map_cons,List.sum_cons]
    ring

theorem marked_slope (hd : 0 < d) (hl : ∀ i ∈ L, i ≤ d) :
    (marks d L).slope = 2 + (L.length : ℤ) := by
  simpa [score,Form.slope] using marked_score hd hl (fun _ => 1)

theorem marked_alt (hd : 0 < d) (hl : ∀ i ∈ L, i ≤ d) :
    alternating (marks d L) = 1 + sign d + (L.map sign).sum :=
  marked_score hd hl sign

theorem marked_rule (hd : 0 < d) (hl : ∀ i ∈ L, i ≤ d) :
    Rule (marks d L) := by
  refine ⟨hd,fun i _ => ?_,?_,?_⟩
  · simp only [marks]; split <;> omega
  · simp only [marks]; omega
  rw [marked_slope hd hl]
  omega

theorem marked_ones (hd : 0 < d) (hl : ∀ i ∈ L, i ≤ d) :
    Positive.Ones (marks d L) ↔ d=1 ∧ L=[] := by
  constructor
  · intro h
    have u : (marks d L).slope = 2 := by
      simp [Form.slope,h.1,h.2.1,h.2.2]
    rw [marked_slope hd hl] at u
    exact ⟨h.1,List.length_eq_zero_iff.mp (by omega)⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

end Greedy.Thirds
