module

public import Conjectures.Greedy.Bounded

/-!
# An effective finite test for survival

All definitions in this file are executable. The bounds are deliberately
conservative. They prove termination, not practical speed for large forms.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Form

variable {F : Form} {a : ℕ → ℤ}

def trials (F : Form) (a : ℕ → ℤ) (k : ℕ) (p : ℤ) : Finset ℤ :=
  (Ioc p (p + searchWidth (k+F.d))).filter (F.Legal a k)

def select (F : Form) (a : ℕ → ℤ) (k : ℕ) (p : ℤ) : ℤ :=
  let s := F.trials a k p
  if hs : s.Nonempty then s.min' hs else p+1

theorem select_spec (F : Form) (a : ℕ → ℤ) (k : ℕ) (p : ℤ) :
    p < F.select a k p ∧ F.select a k p ≤ p + searchWidth (k+F.d) ∧
    ∀ x, p < x → F.Legal a k x → F.select a k p ≤ x ∧ F.Legal a k (F.select a k p) := by
  let s := F.trials a k p
  change _ < (if h : s.Nonempty then s.min' h else p+1) ∧ _
  by_cases h : s.Nonempty
  · have hsel : F.select a k p = s.min' h := by simp [select, s, h]
    obtain ⟨hmem, hok⟩ := mem_filter.mp (s.min'_mem h)
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hmem
    rw [dite_eq_left h, hsel]
    refine ⟨hl,hu,fun x hx hh => ⟨?_,hok⟩⟩
    by_cases hb : x ≤ p + searchWidth (k+F.d)
    · exact min'_le s x (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx,hb⟩,hh⟩)
    omega
  · have hsel : F.select a k p = p+1 := by
      change (if h : s.Nonempty then s.min' h else p+1) = _
      rw [dite_eq_right h]
    rw [dite_eq_right h,hsel]
    refine ⟨by omega,by unfold searchWidth; omega,?_⟩
    intro x _ hx
    obtain ⟨y,lo,hi,ok⟩ := small_candidate hx.2.1 p
    exact (h ⟨y,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,ok⟩⟩).elim

def step (F : Form) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n < F.d then (n : ℤ)+1 else F.select a (n-F.d) (previous a n)

def lookup (xs : Array ℤ) (i : ℕ) : ℤ := xs[i]?.getD 0

/-- Cache previously computed entries, so reading a prefix does not
recursively recompute each of its entries. -/
def table (F : Form) : ℕ → Array ℤ
  | 0 => #[]
  | n+1 => let b := table F n
           b.push (F.step (lookup b) n)

@[simp] theorem table_size (F : Form) (n : ℕ) : (F.table n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [table, Array.size_push, ih]

def history (F : Form) (n : ℕ) := lookup (F.table n)

/-- The actual run while it exists, totalized by a one-step fallback. -/
def compute (F : Form) (n : ℕ) : ℤ := F.step (F.history n) n

theorem history_eq (F : Form) {i n : ℕ} (hi : i < n) :
    F.history n i = F.compute i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [history, table, lookup, Array.getElem?_push, table_size]
    by_cases hn : i = n
    · subst i; rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right hn]; exact ih (by omega)

theorem previous_eq (F : Form) (n : ℕ) :
    previous (F.history n) n = previous F.compute n := by
  unfold previous
  split
  · rfl
  · exact F.history_eq (by omega)

theorem compute_spec (F : Form) (k : ℕ) :
    previous F.compute (k+F.d) < F.compute (k+F.d) ∧
    F.compute (k+F.d) ≤ previous F.compute (k+F.d) + searchWidth (k+F.d) ∧
    ∀ x, previous F.compute (k+F.d) < x → F.Legal F.compute k x →
      F.compute (k+F.d) ≤ x ∧ F.Legal F.compute k (F.compute (k+F.d)) := by
  let b := F.history (k+F.d)
  let p := previous F.compute (k+F.d)
  have hc : F.compute (k+F.d) = F.select b k p := by
    unfold compute step
    rw [ite_eq_right (by omega : ¬ k+F.d < F.d), Nat.add_sub_cancel, previous_eq]
  have h := F.select_spec b k p
  rw [hc]
  refine ⟨h.1,h.2.1,fun x hx ok => ?_⟩
  have h' := h.2.2 x hx (ok.transfer (fun _ hi => (F.history_eq hi).symm))
  exact ⟨h'.1,h'.2.transfer (fun _ hi => F.history_eq hi)⟩

theorem compute_path (F : Form) : F.Path F.compute := by
  have hi (i : ℕ) (h : i < F.d) : F.compute i = (i : ℤ)+1 := by simp [compute, step, h]
  have hlow (n : ℕ) : previous F.compute n < F.compute n := by
    by_cases h : n < F.d
    · rw [hi n h, previous]
      split
      · omega
      · rw [hi _ (by omega)]
        omega
    · have hh := (F.compute_spec (n-F.d)).1
      rwa [Nat.sub_add_cancel (by omega : F.d ≤ n)] at hh
  refine ⟨hi, by simpa [previous] using hlow 0, strictMono_nat_of_lt_succ (fun i => ?_),
    fun k x hx ok => ((F.compute_spec k).2.2 x hx ok).1,
    fun k x hx ok => ((F.compute_spec k).2.2 x hx ok).2, fun k => (F.compute_spec k).2.1⟩
  simpa [previous] using hlow (i+1)

theorem Run.eq_compute (h : F.Run a) : a = F.compute := by
  have hc := F.compute_path
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < F.d
    · rw [h.init n hn, hc.init n hn]
    obtain ⟨k,rfl⟩ : ∃ k, n = k+F.d := ⟨n-F.d, by omega⟩
    have hx : previous F.compute (k+F.d) < a (k+F.d) := by
      unfold previous
      split
      · exact h.pos _
      · rw [← ih _ (by omega)]
        exact h.inc (by omega)
    have hy : previous a (k+F.d) < F.compute (k+F.d) := by
      unfold previous
      split
      · exact hc.pos _
      · rw [ih _ (by omega)]
        exact hc.inc (by omega)
    have h' := (h.accepts k).transfer ih
    have ok := (hc.ready k _ hx h').transfer (fun _ hj => (ih _ hj).symm)
    exact le_antisymm (h.least k _ hy ok) (hc.least k _ hx h')

/-- The only fatal obstruction is an identically fixed trial map. -/
theorem Path.dead_iff (h : F.Path a) (k : ℕ) :
    ¬ F.Legal a k (a (k+F.d)) ↔ F.last = 1 ∧ F.trial a k 0 = 0 := by
  constructor
  · intro bad
    have fixed (x : ℤ) : F.trial a k x = x := by
      by_contra hn
      obtain ⟨y,lo,_,ok⟩ := small_candidate hn (previous a (k+F.d))
      exact bad (h.ready k y lo ok)
    have h0 := fixed 0
    have h1 := fixed 1
    refine ⟨?_,h0⟩
    unfold trial at h0 h1
    linarith
  · rintro ⟨hc,h0⟩ ok
    apply ok.2.1
    unfold trial at *
    rw [hc]
    linarith

theorem survives_of_last (F : Form) (hl : F.last ≠ 1) : F.Run F.compute := by
  have h := F.compute_path
  refine ⟨h.init,h.first,h.inc,?_,h.least⟩
  intro k
  by_contra bad
  exact hl ((h.dead_iff k).mp bad).1

/-- A bounded test with a proved stopping index. The absolute cutoff
is inclusive, in zero-based term indices, including the initial terms. -/
def survives (F : Form) : Bool :=
  if F.last = 1 then
    decide (∀ k < 2*F.startIndex+1, k+F.d ≤ 2*F.startIndex → F.trial F.compute k 0 ≠ 0)
  else true

theorem survives_iff (F : Form) (hs : 2 ≤ F.slope) :
    F.survives = true ↔ ∃ a, F.Run a := by
  by_cases hl : F.last = 1
  · rw [survives, ite_eq_left hl, decide_eq_true_eq]
    have hc := F.compute_path
    constructor
    · intro h
      refine ⟨F.compute,hc.init,hc.first,hc.inc,fun k => ?_,hc.least⟩
      rcases le_or_gt (k+F.d) (2*F.startIndex) with hle | hle
      · by_contra bad
        exact h k (by omega) hle ((hc.dead_iff k).mp bad).2
      · exact (hc.envelope hs).2 k hle
    · rintro ⟨a,ha⟩ k _ _ hz
      rw [ha.eq_compute] at ha
      exact (hc.dead_iff k).mpr ⟨hl,hz⟩ (ha.accepts k)
  · rw [survives, ite_eq_right hl]
    exact iff_of_true rfl ⟨_,F.survives_of_last hl⟩

/-- An optional early stopping rule. A single verified prefix with
sufficient height and small past gaps certifies the entire tail. -/
theorem Path.stabilize (h : F.Path a) (hs : 2 ≤ F.slope)
    {n : ℕ} {L : ℤ} (hl : F.cutoff 1 < L)
    (high : (F.cost+1) * ((F.d : ℤ)*L) < a n)
    (past : ∀ i < n+F.d, a (i+1) - a i ≤ L) :
    (∀ i, a (i+1) - a i ≤ L) ∧ ∀ k, n < k → F.Legal a k (a (k+F.d)) := by
  have tail (i : ℕ) : a (i+1) - a i ≤ L ∧
      (n+F.d ≤ i → F.Legal a (i+1-F.d) (a (i+1))) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < n+F.d
      · exact ⟨past _ hi,fun _ => by omega⟩
      let k := i+1-F.d
      have kn : n ≤ k := by unfold k; omega
      have ok := h.next hs (by decide : (0:ℤ) ≤ 1) hl (show k+F.d = i+1 by unfold k; omega)
        (high.trans_le (h.inc.monotone kn)) (fun j hj => by simpa using (ih j hj).1)
        (fun j _ hj => (ih j hj).1)
      exact ⟨ok.1,fun _ => ok.2⟩
  refine ⟨fun i => (tail i).1, fun k hk => ?_⟩
  have hh := (tail (k+F.d-1)).2 (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k+F.d), Nat.add_sub_cancel] at hh

theorem prefix_certificate (hs : 2 ≤ F.slope) {n : ℕ} {L : ℤ} (hl : F.cutoff 1 < L)
    (high : (F.cost+1) * ((F.d : ℤ)*L) < F.compute n)
    (past : ∀ i < n+F.d, F.compute (i+1) - F.compute i ≤ L)
    (legal : ∀ k ≤ n, F.Legal F.compute k (F.compute (k+F.d))) :
    F.Run F.compute ∧ ∀ i, F.compute (i+1) - F.compute i ≤ L := by
  have hc := F.compute_path
  obtain ⟨h1,h2⟩ := hc.stabilize hs hl high past
  exact ⟨⟨hc.init,hc.first,hc.inc,fun k => (le_or_gt k n).elim (legal k) (h2 k),hc.least⟩,h1⟩

end Greedy.Form
