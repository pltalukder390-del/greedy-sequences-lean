module

public import FollowUp.Model

/-!
# Existence and exact coverage for two forward rules

We first construct a greedy sequence avoiding all completed windows. If
each new window exceeds its last entry, this is also the full three-test
greedy sequence. The two lengths may differ.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Several

variable {F G : Form} {a b : ℕ → ℤ} {n i : ℕ} {x : ℤ}

/-- Freshness at step n tests the windows ending strictly before n. -/
def Fresh (F : Form) (a : ℕ → ℤ) (n : ℕ) (x : ℤ) : Prop :=
  ∀ j, j+F.d < n → F.value a j ≠ x

structure Forward (F : Form) : Prop where
  wide : 0 < F.d
  above : ∀ a : ℕ → ℤ, (∀ i, 0 < a i) → ∀ k x, 0 < x → x < F.trial a k x

theorem weights_forward {u v : ℕ} {hv : 0 < v} (sum : 2 ≤ u+v) :
    Forward (weights u v hv) := by
  refine ⟨Nat.zero_lt_one,?_⟩
  intro a pos k y hy
  simp only [Form.trial,weights,sum_range_one,Nat.add_zero]
  have one := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ v by omega) hy.le
  by_cases p : 0 < u
  · have := mul_pos (show (0:ℤ) < u by omega) (pos k)
    linarith
  have := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ v by omega) hy.le
  rw [show u = 0 by omega,Nat.cast_zero,zero_mul]
  omega

theorem Fresh.transfer (h : Fresh F a n x) (eq : ∀ j < n, a j = b j) :
    Fresh F b n x := by
  intro j hj
  have same : F.value a j = F.value b j := by
    unfold Form.value Form.trial
    rw [eq (j+F.d) hj]
    congr 1
    exact sum_congr rfl fun k hk => by rw [eq (j+k) (by have := mem_range.mp hk; omega)]
  rw [← same]
  exact h j hj

theorem Forward.allowed (p : Forward F) (inc : StrictMono a)
    (pos : ∀ i, 0 < a i) (lo : a i < x) :
    Allowed F a (i+1) x ↔ Fresh F a (i+1) x := by
  constructor
  · intro ok j hj
    exact (ok (i+1-F.d) (by omega)).1 j (by omega)
  intro ok k hk
  have hi := p.above a pos k x ((pos i).trans lo)
  refine ⟨fun j hj => ok j (by omega),hi.ne',?_⟩
  intro j hj
  exact ((inc.monotone (show j ≤ i by omega)).trans_lt (lo.trans hi)).ne'

def Trial (F G : Form) (a : ℕ → ℤ) (i r : ℕ) : Prop :=
  0 < r ∧ Fresh F a (i+1) (a i+r) ∧ Fresh G a (i+1) (a i+r)

theorem exists_trial (F G : Form) (a : ℕ → ℤ) (i : ℕ) :
    ∃ r, Trial F G a i r := by
  let f (j : ℕ) := max (F.value a j) (G.value a j)
  obtain ⟨j,_,up⟩ := exists_max_image (range (i+1)) f ⟨i,mem_range.mpr (by omega)⟩
  refine ⟨(f j-a i).toNat+1,by omega,?_,?_⟩
  · intro k hk
    have h := (le_max_left (F.value a k) (G.value a k)).trans
      (up k (mem_range.mpr (by omega)))
    omega
  intro k hk
  have h := (le_max_right (F.value a k) (G.value a k)).trans
    (up k (mem_range.mpr (by omega)))
  omega

noncomputable def pick (F G : Form) (a : ℕ → ℤ) (i : ℕ) : ℤ := by
  classical
  exact a i + ↑(Nat.find (exists_trial F G a i))

theorem pick_spec (F G : Form) (a : ℕ → ℤ) (i : ℕ) :
    a i < pick F G a i ∧ Fresh F a (i+1) (pick F G a i) ∧
    Fresh G a (i+1) (pick F G a i) ∧
    ∀ x, a i < x → Fresh F a (i+1) x → Fresh G a (i+1) x → pick F G a i ≤ x := by
  classical
  have p := Nat.find_spec (exists_trial F G a i)
  unfold pick
  refine ⟨by have := p.1; omega,p.2.1,p.2.2,?_⟩
  intro x hx u v
  have tr : Trial F G a i (x-a i).toNat := by
    unfold Trial
    rw [show a i + ((x-a i).toNat:ℤ) = x by omega]
    exact ⟨by omega,u,v⟩
  have := Nat.find_min' (exists_trial F G a i) tr
  omega

noncomputable def stage (F G : Form) (n : ℕ) (old : ∀ i, i < n → ℤ) : ℤ :=
  match n with
  | 0 => 1
  | i+1 => pick F G (fun j => if h : j < i+1 then old j h else 0) i

noncomputable def sequence (F G : Form) : ℕ → ℤ :=
  Nat.strongRec (motive := fun _ => ℤ) (stage F G)

theorem sequence_step (F G : Form) (i : ℕ) :
    let a := sequence F G
    a i < a (i+1) ∧ Fresh F a (i+1) (a (i+1)) ∧ Fresh G a (i+1) (a (i+1)) ∧
    ∀ x, a i < x → Fresh F a (i+1) x → Fresh G a (i+1) x → a (i+1) ≤ x := by
  let b (j : ℕ) := if j < i+1 then sequence F G j else 0
  have eq (j : ℕ) (hj : j < i+1) : b j = sequence F G j := by unfold b; rw [ite_eq_left hj]
  have e : sequence F G (i+1) = pick F G b i := by
    unfold sequence
    rw [Nat.strongRec_eq]
    simp only [stage,b,sequence,dite_eq_ite]
  have p := pick_spec F G b i
  rw [← e,eq i (by omega)] at p
  exact ⟨p.1,p.2.1.transfer eq,p.2.2.1.transfer eq,fun y lo u v =>
    p.2.2.2 y lo (u.transfer fun j hj => (eq j hj).symm)
      (v.transfer fun j hj => (eq j hj).symm)⟩

theorem exists_run (p : Forward F) (q : Forward G) : Run F G (sequence F G) := by
  let a := sequence F G
  have first : a 0 = 1 := by unfold a sequence; rw [Nat.strongRec_eq]; rfl
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun i => (sequence_step F G i).1
  have pos (i : ℕ) : 0 < a i := (show 0 < a 0 by omega).trans_le (inc.monotone (Nat.zero_le i))
  refine ⟨first,inc,?_,?_⟩
  · intro n hn
    obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    have s := sequence_step F G i
    exact ⟨(p.allowed inc pos s.1).mpr s.2.1,(q.allowed inc pos s.1).mpr s.2.2.1⟩
  intro i x lo u v
  exact (sequence_step F G i).2.2.2 x lo ((p.allowed inc pos lo).mp u)
    ((q.allowed inc pos lo).mp v)

theorem Run.growth (h : Run F G a) (i : ℕ) : (i:ℤ)+1 ≤ a i := by
  induction i with
  | zero => rw [h.first]; omega
  | succ i ih => have := h.inc (show i < i+1 by omega); omega

theorem Run.bracket (h : Run F G a) (hx : 0 < x) :
    ∃ i, a i ≤ x ∧ x < a (i+1) := by
  have hex : ∃ i, x < a i := ⟨x.toNat,by have := h.growth x.toNat; omega⟩
  classical
  let j := Nat.find hex
  have hi : x < a j := Nat.find_spec hex
  have hj : 0 < j := h.inc.lt_iff_lt.mp (by rw [h.first]; omega)
  refine ⟨j-1,le_of_not_gt (Nat.find_min hex (show j-1 < j by omega)),?_⟩
  rwa [Nat.sub_add_cancel hj]

def Output (F : Form) (a : ℕ → ℤ) (x : ℤ) : Prop := ∃ j, F.value a j = x

theorem Run.omit (h : Run F G a) (p : Forward F) (out : Output F a x) :
    ¬ Occurs a x := by
  obtain ⟨j,rfl⟩ := out
  rintro ⟨k,eq⟩
  exact h.avoids p.wide j k eq.symm

theorem Run.skipped (h : Run F G a) (p : Forward F) (q : Forward G)
    (lo : a i < x) (hi : x < a (i+1)) :
    (∃ j, j+F.d < i+1 ∧ F.value a j = x) ∨ (∃ j, j+G.d < i+1 ∧ G.value a j = x) := by
  by_contra! no
  exact hi.not_ge (h.least i x lo ((p.allowed h.inc h.pos lo).mpr no.1)
    ((q.allowed h.inc h.pos lo).mpr no.2))

theorem Run.hole (h : Run F G a) (p : Forward F) (q : Forward G) (hx : 0 < x) :
    ¬ Occurs a x ↔ Output F a x ∨ Output G a x := by
  constructor
  · intro miss
    obtain ⟨i,lo,hi⟩ := h.bracket hx
    rcases h.skipped p q (lt_of_le_of_ne lo (fun e => miss ⟨i,e⟩)) hi with
      ⟨j,_,e⟩|⟨j,_,e⟩
    · exact Or.inl ⟨j,e⟩
    exact Or.inr ⟨j,e⟩
  exact fun out => out.elim (h.omit p) (h.swap.omit q)

end Greedy.Several
