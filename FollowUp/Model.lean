module

public import Conjectures.Greedy.Automatic
public import Conjectures.Greedy.Counting

/-!
# Several simultaneous avoidance rules

Thanh, *Greedy Sequences Avoiding Several Linear Expressions*, volume 2,
§§1.1–1.2. In the zero-based numbering used throughout the project the
step at index n has n earlier terms. Each rule becomes active at its own
window length. No common initial block beyond the first term is imposed.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Several

def Allowed (F : Form) (a : ℕ → ℤ) (n : ℕ) (x : ℤ) : Prop :=
  ∀ k, k + F.d = n → F.Legal a k x

structure Run (F G : Form) (a : ℕ → ℤ) : Prop where
  first : a 0 = 1
  inc : StrictMono a
  accepts : ∀ n, 0 < n → Allowed F a n (a n) ∧ Allowed G a n (a n)
  least : ∀ i x, a i < x → Allowed F a (i+1) x → Allowed G a (i+1) x → a (i+1) ≤ x

variable {F G : Form} {a b : ℕ → ℤ} {n : ℕ} {x : ℤ}

theorem Allowed.transfer (h : Allowed F a n x)
    (eq : ∀ j < n, a j = b j) : Allowed F b n x := by
  intro k hkn
  exact (h k hkn).transfer (by rwa [hkn])

theorem short (e : F.d = 1) (i : ℕ) (a : ℕ → ℤ) (x : ℤ) :
    Allowed F a (i+1) x ↔ F.Legal a i x := by
  constructor
  · exact fun h => h i (by omega)
  intro h k hk
  rwa [show k=i by omega]

theorem Run.pos (h : Run F G a) (i : ℕ) : 0 < a i :=
  lt_of_lt_of_le (by rw [h.first]; omega) (h.inc.monotone (Nat.zero_le i))

theorem Run.swap (h : Run F G a) : Run G F a :=
  ⟨h.first,h.inc,fun i hi => (h.accepts i hi).symm,
    fun i z hz hg hf => h.least i z hz hf hg⟩

theorem Run.unique (h : Run F G a) (v : Run F G b) : a = b := by
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [h.first, v.first]
    | succ i =>
      have eq := ih i (by omega)
      have rev := fun j hj => (ih j hj).symm
      obtain ⟨af,ag⟩ := h.accepts (i+1) (by omega)
      obtain ⟨bf,bg⟩ := v.accepts (i+1) (by omega)
      exact le_antisymm
        (h.least i _ (eq ▸ v.inc (show i < i+1 by omega))
          (bf.transfer rev) (bg.transfer rev))
        (v.least i _ (eq ▸ h.inc (show i < i+1 by omega))
          (af.transfer ih) (ag.transfer ih))

theorem Run.avoids (h : Run F G a) (hd : 0 < F.d) (k i : ℕ) :
    F.value a k ≠ a i := by
  have ok : F.Legal a k (a (k+F.d)) :=
    (h.accepts _ (show 0 < k+F.d by omega)).1 k rfl
  rcases lt_trichotomy i (k+F.d) with lo|e|hi
  · exact ok.2.2 i lo
  · rw [e]
    exact ok.2.1
  · exact ((h.accepts i (by omega)).1 (i-F.d) (by omega)).1 k (by omega)

/-- Adding a second rule leaves a two-term run unchanged precisely when
every chosen term passes the additional rule. -/
theorem inherit_iff (hd : F.d = 1) (h : F.Run a) :
    Run F G a ↔ ∀ i, Allowed G a (i+1) (a (i+1)) := by
  refine ⟨fun r i => (r.accepts _ (by omega : 0 < i+1)).2, fun ok => ?_⟩
  refine ⟨by simpa using h.init 0 (by omega),h.inc,?_,?_⟩
  · intro n hn
    obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    exact ⟨(short hd _ _ _).mpr (by simpa only [hd] using h.accepts i),ok i⟩
  intro i x low leg _
  simpa only [hd] using h.least i x (by simpa [hd]) ((short hd _ _ _).mp leg)

/-- The form (u,v), with u and v positive in the applications below. -/
def weights (u v : ℕ) (hv : 0 < v) : Form where
  d := 1
  c _ := u
  last := v
  last_ne := by omega

theorem weights_value {u v : ℕ} {hv : 0 < v} (a : ℕ → ℤ) (k : ℕ) :
    (weights u v hv).value a k = u*a k + v*a (k+1) := by
  simp [Form.value,Form.trial,weights]

theorem weights_slope {u v : ℕ} {hv : 0 < v} :
    (weights u v hv).slope = u + (v : ℤ) := by
  simp [Form.slope,weights]

end Greedy.Several
