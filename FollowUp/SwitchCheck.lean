module

public import FollowUp.SwitchNode

/-!
# Soundness of a finite certificate for a word of gaps
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Mixed

def Ready (u : Node) (m : ℤ) (d : ℕ) : Prop :=
  (d:ℤ)≠m ∧ u.Good d

instance (u : Node) (m : ℤ) (d : ℕ) : Decidable (Ready u m d) := by
  unfold Ready
  infer_instance

def Step (u : Node) (m : ℤ) (d : ℕ) : Prop :=
  0<d ∧ d≤5 ∧ -8≤u.need d ∧ Ready u m d ∧
  ∀ t<d, 0<t → ¬Ready u m t

instance (u : Node) (m : ℤ) (d : ℕ) : Decidable (Step u m d) := by
  unfold Step
  infer_instance

def Checks (u : Node) (m : ℤ) (w : List ℕ) (v : Node) : Prop :=
  match w with
  | [] => u=v
  | d::rest => Step u m d ∧ Checks (u.next d) (m-d) rest v

instance (u : Node) (m : ℤ) (w : List ℕ) (v : Node) : Decidable (Checks u m w v) := by
  induction w generalizing u m with
  | nil => rw [Checks]; infer_instance
  | cons d rest ih =>
    rw [Checks]
    have : Decidable (Checks (u.next d) (m-d) rest v) := ih _ _
    infer_instance

/-- The first rule has exactly the indicated mark in the interval. A
nonpositive offset means there is no mark in this interval. -/
def Mask (L : ℕ) (a : ℕ → ℤ) (i : ℕ) (D m : ℤ) : Prop :=
  ∀ t : ℤ, 0<t → t≤D → ((∃ j, mark L a j=a i+t) ↔ t=m)

def Trace (a : ℕ → ℤ) (i : ℕ) : List ℕ → Prop
  | [] => True
  | d::rest => a (i+1)=a i+d ∧ Trace a (i+1) rest

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i d : ℕ} {u v : Node}
  {m D : ℤ} {w : List ℕ}

theorem Step.sound (s : Step u m d) (r : Run (P L h) Q a) (p : At a i u)
    (q : Mask L a i D m) (fits : (d:ℤ)≤D) : a (i+1)=a i+d := by
  obtain ⟨pos,_,lo,⟨no,ok⟩,early⟩ := s
  have fresh (j : ℕ) : mark L a j≠a i+d := fun e =>
    no ((q d (by omega) fits).mp ⟨j,e⟩)
  have lt : a i<a i+d := by omega
  have le := r.least i _ lt (pass r lt fresh) (p.legal r.inc pos lo ok)
  have up := r.inc (show i<i+1 by omega)
  by_contra bad
  let t := (a (i+1)-a i).toNat
  have e : a (i+1)=a i+t := by unfold t; omega
  have tg : 0<t ∧ t<d := by omega
  apply early t tg.2 tg.1
  constructor
  · intro eq
    obtain ⟨j,hj⟩ := (q t (by omega) (by omega)).mpr eq
    exact missing r j (i+1) (hj.trans e.symm)
  apply p.good
  rw [← e]
  exact (r.accepts (i+1) (by omega)).2

theorem Checks.sound (c : Checks u m w v) (r : Run (P L h) Q a)
    (p : At a i u) (q : Mask L a i w.sum m) :
    At a (i+w.length) v ∧ a (i+w.length)=a i+w.sum ∧ Trace a i w := by
  induction w generalizing u i m with
  | nil =>
    rw [Checks] at c
    subst v
    simpa [Trace] using p
  | cons d rest ih =>
    rw [Checks] at c
    rw [List.sum_cons,Nat.cast_add] at q
    have e := c.1.sound r p q (by omega)
    have pp := p.update r.inc c.1.1 c.1.2.1 e
    have qq : Mask L a (i+1) rest.sum (m-d) := by
      intro t ht lt
      rw [e,add_assoc,q (d+t) (by omega) (by omega)]
      omega
    obtain ⟨atv,sum,tr⟩ := ih c.2 pp qq
    rw [List.length_cons,show i+(rest.length+1)=i+1+rest.length by omega,
      List.sum_cons,Nat.cast_add,Trace]
    exact ⟨atv,by omega,e,tr⟩

end Greedy.Switch
