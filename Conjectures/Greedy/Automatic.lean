module

public import Conjectures.Greedy.Locality
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Automaticity in base S

The machine reads most significant digit first. The statement is for
all finite strings over Fin b, including leading zeros and the empty
string. The digit semantics and DFA are those of Mathlib.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy

/-- Value in ordinary reading order. Mathlib's `ofDigits` takes little-endian digits. -/
def readDigits {b : ℕ} (ds : List (Fin b)) : ℕ :=
  Nat.ofDigits b (ds.reverse.map Fin.val)

theorem readDigits_append {b : ℕ} (ds : List (Fin b)) (r : Fin b) :
    readDigits (ds ++ [r]) = b * readDigits ds + r.val := by
  simp [readDigits, Nat.ofDigits_cons, Nat.add_comm]

/-- Every natural number has a word over this alphabet with the required value. -/
theorem readDigits_surjective {b : ℕ} (hb : 2 ≤ b) :
    Function.Surjective (@readDigits b) := by
  intro n
  let v : List (Fin b) := (b.digits n).attach.map (fun d => ⟨d.val, Nat.digits_lt_base hb d.property⟩)
  refine ⟨v.reverse, ?_⟩
  simp [v, readDigits, List.map_map, Function.comp_def, Nat.ofDigits_digits]

def Automatic (b : ℕ) (A : ℕ → Prop) : Prop :=
  2 ≤ b ∧ ∃ σ : Type, Finite σ ∧ ∃ M : DFA (Fin b) σ,
    ∀ ds, ds ∈ M.accepts ↔ A (readDigits ds)

/-- A shared construction for acceptors and automata with output.
A representative integer is selected for each reachable state. -/
theorem machine_of_key {b : ℕ} {σ : Type} (key : ℕ → σ) (A : ℕ → Prop)
    (step : ∀ p q, key p = key q → ∀ r : Fin b,
      key (b*p+r.val) = key (b*q+r.val)) :
    ∃ (rep : σ → ℕ) (M : DFA (Fin b) σ),
      (∀ n, key (rep (key n)) = key n) ∧ (∀ ds, M.eval ds = key (readDigits ds)) ∧
      ∀ q, q ∈ M.accept ↔ A (rep q) := by
  classical
  let rep : σ → ℕ := fun s => if h : ∃ n, key n = s then h.choose else 0
  have hr (n : ℕ) : key (rep (key n)) = key n := by
    have h : ∃ m, key m = key n := ⟨n, rfl⟩
    unfold rep
    rw [dite_eq_left h]
    exact h.choose_spec
  let M : DFA (Fin b) σ :=
    { start := key 0
      step := fun s r => key (b * rep s + r.val)
      accept := {s | A (rep s)} }
  have heval (ds : List (Fin b)) : M.eval ds = key (readDigits ds) := by
    induction ds using List.reverseRecOn with
    | nil => rfl
    | append_singleton ds r ih =>
      rw [DFA.eval_append_singleton, ih, readDigits_append]
      exact step _ _ (hr _) r
  exact ⟨rep,M,hr,heval,fun _ => Iff.rfl⟩

/-- Finite-state recognition of a predicate. -/
theorem automatic_of_key {b : ℕ} (hb : 2 ≤ b) {A : ℕ → Prop}
    {σ : Type} [Finite σ] (key : ℕ → σ)
    (output : ∀ p q, key p = key q → (A p ↔ A q))
    (step : ∀ p q, key p = key q → ∀ r : Fin b,
      key (b*p+r.val) = key (b*q+r.val)) :
    Automatic b A := by
  obtain ⟨rep,M,hr,heval,hacc⟩ := machine_of_key key A step
  refine ⟨hb, σ, inferInstance, M, fun ds => ?_⟩
  rw [DFA.mem_accepts, heval, hacc]
  exact output _ _ (hr _)

/-- A finite automaton with an integer output on each state. -/
def AutomaticOutput (b : ℕ) (f : ℕ → ℤ) : Prop :=
  2 ≤ b ∧ ∃ σ : Type, Finite σ ∧ ∃ (M : DFA (Fin b) σ) (out : σ → ℤ),
    ∀ ds, out (M.eval ds) = f (readDigits ds)

theorem output_of_key {b : ℕ} (hb : 2 ≤ b) {f : ℕ → ℤ}
    {σ : Type} [Finite σ] (key : ℕ → σ)
    (output : ∀ p q, key p = key q → f p = f q)
    (step : ∀ p q, key p = key q → ∀ r : Fin b,
      key (b*p+r.val) = key (b*q+r.val)) :
    AutomaticOutput b f := by
  obtain ⟨rep,M,hr,heval,_⟩ := machine_of_key key (fun _ => False) step
  refine ⟨hb, σ, inferInstance, M, f ∘ rep, fun ds => ?_⟩
  rw [heval]
  exact output _ _ (hr _)

open Finset

/-- Small centers have a tag of their own. This avoids relying on a
translation rule at exceptional positions near the initial segment. -/
abbrev State (R : ℤ) :=
  Fin (R.toNat + 1) × (↥(Icc (-R) R) → Bool)

noncomputable def window (a : ℕ → ℤ) (R : ℤ) (p : ℕ) : State R := by
  classical
  exact (⟨min p R.toNat, by omega⟩, fun z => decide (Occurs a ((p : ℤ)+z.val)))

theorem window_eq {a : ℕ → ℤ} {R : ℤ} {p q : ℕ} :
    window a R p = window a R q ↔
      (p = q ∨ (R ≤ (p : ℤ) ∧ R ≤ (q : ℤ))) ∧ Agree a R p q := by
  classical
  simp only [window, Prod.mk.injEq, Fin.mk.injEq]
  constructor
  · rintro ⟨hm, he⟩
    refine ⟨by omega, fun z hz => ?_⟩
    exact decide_eq_decide.mp (congrFun he ⟨z, mem_Icc.mpr (abs_le.mp hz)⟩)
  · rintro ⟨hm, he⟩
    refine ⟨by omega, ?_⟩
    funext z
    exact decide_eq_decide.mpr (he z.val (abs_le.mpr (mem_Icc.mp z.property)))

namespace Form

variable {F : Form} {a : ℕ → ℤ}

/-- The locality-to-automaticity implication, including the initial exceptions. -/
theorem automatic_of_bounded (h : F.Run a) (hs : 2 ≤ F.slope)
    {G : ℤ} (hg : 0 < G) (gaps : ∀ i, a (i+1) - a i ≤ G) :
    Automatic F.slope.toNat (fun n => Occurs a (n : ℤ)) := by
  have hr := radius_pos (F := F) hs hg
  apply automatic_of_key (by omega) (window a (F.radius G))
  · intro p q hkey
    simpa using (window_eq.mp hkey).2 0 (by simpa using hr.le)
  intro p q hkey r
  obtain ⟨hpq, same⟩ := window_eq.mp hkey
  rcases hpq with rfl | ⟨hp,hq⟩
  · rfl
  have hd : (r.val : ℤ) < F.slope := by have := r.isLt; omega
  have low (n : ℕ) : (n : ℤ) ≤ F.slope * n + r.val := by
    have hn := mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg n)
    omega
  rw [window_eq]
  simp only [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (show 0 ≤ F.slope by omega)]
  exact ⟨Or.inr ⟨hp.trans (low p), hq.trans (low q)⟩,
    agree_child h hs hg gaps hp hq same (Int.natCast_nonneg _) hd⟩

/-- Conjecture 1.18 (Thanh, v2.1). The base is exactly the sum of the
coefficients. No bound on the gaps is assumed in this statement. -/
theorem automatic (h : F.Run a) (hs : 2 ≤ F.slope) :
    Automatic F.slope.toNat (fun n => Occurs a (n : ℤ)) := by
  obtain ⟨_, hg, hgaps⟩ := bounded_gaps h hs
  exact automatic_of_bounded h hs hg hgaps

end Form
end Greedy
