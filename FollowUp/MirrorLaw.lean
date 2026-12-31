module

public import FollowUp.Model

/-!
# A geometric criterion for two reversed sum-one rules
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mirror
open Finset Several

/-- The coefficient pair (p+1,−p). -/
def back (p : ℤ) (hp : 0 < p) : Form where
  d := 1
  c _ := p+1
  last := -p
  last_ne := by omega

/-- The reversed pair (−p,p+1). -/
def front (p : ℤ) (hp : 0 < p) : Form where
  d := 1
  c _ := -p
  last := p+1
  last_ne := by omega

/-- Two consecutive members of an integer set. -/
structure Edge (A : ℤ → Prop) (x y : ℤ) : Prop where
  left : A x
  right : A y
  lt : x < y
  empty : ∀ z, x < z → z < y → ¬A z

/-- Either the trial hits a past term, or the trial is a previous forward image. -/
def Blocked (p : ℤ) (A : ℤ → Prop) (x z : ℤ) : Prop :=
  A (x-p*(z-x)) ∨ ∃ u v, Edge A u v ∧ v+p*(v-u) = z

/-- Geometric certificate at x. -/
structure Step (p : ℤ) (A : ℤ → Prop) (x y : ℤ) : Prop extends Edge A x y where
  backFree : ¬A (x-p*(y-x))
  frontFree : ¬A (y+p*(y-x))
  cover : ∀ z, x < z → z < y → Blocked p A x z

structure Valid (p : ℤ) (A : ℤ → Prop) : Prop where
  one : A 1
  positive : ∀ x, A x → 0 < x
  step : ∀ x, A x → ∃ y, Step p A x y

variable {p x y z : ℤ} {A : ℤ → Prop} {hp : 0 < p} {a : ℕ → ℤ}

theorem Edge.unique (h : Edge A x y) (k : Edge A x z) : y = z := by
  rcases lt_trichotomy y z with hlt|he|hgt
  · exact False.elim (k.empty y h.lt hlt h.right)
  · exact he
  · exact False.elim (h.empty z k.lt hgt k.right)

theorem back_trial (hp : 0 < p) (a : ℕ → ℤ) (i : ℕ) (z : ℤ) :
    (back p hp).trial a i z = a i-p*(z-a i) := by
  simp [Form.trial, back]
  ring

theorem front_trial (hp : 0 < p) (a : ℕ → ℤ) (i : ℕ) (z : ℤ) :
    (front p hp).trial a i z = z+p*(z-a i) := by
  simp [Form.trial, front]
  ring

theorem back_value (hp : 0 < p) (a : ℕ → ℤ) (i : ℕ) :
    (back p hp).value a i = a i-p*(a (i+1)-a i) :=
  back_trial hp a i _

theorem front_value (hp : 0 < p) (a : ℕ → ℤ) (i : ℕ) :
    (front p hp).value a i = a (i+1)+p*(a (i+1)-a i) :=
  front_trial hp a i _

theorem Valid.enumerate (h : Valid p A) :
    ∃ a : ℕ → ℤ, a 0 = 1 ∧ ∀ i, Step p A (a i) (a (i+1)) := by
  let f (u : {x // A x}) : {x // A x} :=
    ⟨(h.step u.1 u.2).choose, (h.step u.1 u.2).choose_spec.right⟩
  let b : ℕ → {x // A x} := Nat.rec ⟨1,h.one⟩ (fun _ u => f u)
  exact ⟨fun i => (b i).1, rfl, fun i => (h.step _ (b i).2).choose_spec⟩

theorem covers (h : Valid p A) (ha : a 0 = 1) (s : ∀ i, Step p A (a i) (a (i+1))) :
    ∀ x, Occurs a x ↔ A x := by
  intro x
  constructor
  · rintro ⟨i,rfl⟩
    exact (s i).left
  intro hx
  have walk : ∀ i, x ≤ a i → Occurs a x := by
    intro i hi
    induction i with
    | zero => exact ⟨0,by have := h.positive _ hx; omega⟩
    | succ i ih =>
      by_cases he : x = a (i+1)
      · exact ⟨i+1,he.symm⟩
      apply ih
      by_contra! gt
      exact (s i).empty x gt (by omega) hx
  have grow : ∀ i : ℕ, (i : ℤ)+1 ≤ a i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => have := (s i).lt; omega
  exact walk x.toNat (by have := grow x.toNat; omega)

theorem realize (h : Valid p A) (hp : 0 < p) :
    ∃ a, Several.Run (back p hp) (front p hp) a ∧ ∀ x, Occurs a x ↔ A x := by
  obtain ⟨a,ha,s⟩ := h.enumerate
  have allA := covers h ha s
  have mono : StrictMono a := strictMono_nat_of_lt_succ (fun i => (s i).lt)
  have mem (j : ℕ) : A (a j) := (s j).left
  refine ⟨a,⟨ha,mono,?_,?_⟩,allA⟩
  · intro n hn
    obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
    have gap := (s i).lt
    have pos := mul_pos hp (sub_pos.mpr gap)
    refine ⟨(short (F := back p hp) rfl _ _ _).mpr ⟨?_,?_,?_⟩,
      (short (F := front p hp) rfl _ _ _).mpr ⟨?_,?_,?_⟩⟩
    · intro j hj
      rw [back_value]
      have := mul_pos hp (sub_pos.mpr (s j).lt)
      have := mono hj
      omega
    · rw [back_trial]
      omega
    · intro j _ he
      rw [back_trial] at he
      apply (s i).backFree
      rw [he]
      exact mem j
    · intro j _ he
      rw [front_value] at he
      apply (s j).frontFree
      rw [he]
      exact mem _
    · rw [front_trial]
      omega
    · intro j hj
      rw [front_trial]
      have := mono (show j < i+1 from hj)
      omega
  intro i z hzi hb hf
  by_contra! hlt
  rcases (s i).cover z hzi hlt with hit|⟨u,v,edge,he⟩
  · obtain ⟨j,hj⟩ := (allA _).mpr hit
    have pos := mul_pos hp (sub_pos.mpr hzi)
    have lt := mono.lt_iff_lt.mp (show a j < a i by omega)
    apply ((short (F := back p hp) rfl _ _ _).mp hb).2.2 j (Nat.lt_succ_of_lt lt)
    rw [back_trial,hj]
  obtain ⟨j,rfl⟩ := (allA _).mpr edge.left
  have eq := edge.unique (s j).toEdge
  subst v
  have pos := mul_pos hp (sub_pos.mpr (s j).lt)
  have lt := mono.lt_iff_lt.mp (show a (j+1) < a (i+1) by omega)
  apply ((short (F := front p hp) rfl _ _ _).mp hf).1 j (by omega)
  rw [front_value,he]

theorem Valid.characterize (h : Valid p A) (r : Several.Run (back p hp) (front p hp) a) :
    ∀ x, Occurs a x ↔ A x := by
  obtain ⟨b,s,hb⟩ := realize h hp
  rwa [r.unique s]

end Greedy.Mirror
