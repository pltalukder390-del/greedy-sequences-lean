module

public import FollowUp.MixedBound

/-!
# The pending marks of the pair (1,1) and (-3,4)
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Exact
open Finset Several

abbrev Pathway (a : ℕ → ℤ) := Run firstRule (shift 3) a

def markP (a : ℕ → ℤ) (i : ℕ) := a i+a (i+1)
def markQ (a : ℕ → ℤ) (i : ℕ) := a (i+1)+3*(a (i+1)-a i)

def Pending (a : ℕ → ℤ) (i u : ℕ) : Prop :=
  ∀ k : ℕ, 0<k → (u.testBit (k-1)=true ↔ ∃ j<i, markQ a j=a i+k)

def bump (u k : ℕ) : ℕ := (u >>> k) ||| 2^(3*k-1)

variable {a : ℕ → ℤ} {i j k u : ℕ}

theorem markP_mono (r : Pathway a) : StrictMono (markP a) :=
  fun _ _ h => add_lt_add (r.inc h) (r.inc (Nat.succ_lt_succ h))

theorem initial (a : ℕ → ℤ) : Pending a 0 0 := by
  intro k _
  simp

theorem Pending.next (p : Pending a i u) (hk : 0<k)
    (e : a (i+1)=a i+k) : Pending a (i+1) (bump u k) := by
  intro t ht
  rw [bump,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq,show k+(t-1)=k+t-1 by omega,p (k+t) (by omega)]
  constructor
  · rintro (⟨j,l,v⟩|eq)
    · exact ⟨j,by omega,by omega⟩
    exact ⟨i,by omega,by unfold markQ; omega⟩
  rintro ⟨j,l,v⟩
  rcases lt_or_eq_of_le (show j≤i by omega) with b|rfl
  · exact Or.inl ⟨j,b,by omega⟩
  right
  unfold markQ at v
  omega

theorem valueP (a : ℕ → ℤ) (i : ℕ) : firstRule.value a i = markP a i := by
  simp [firstRule,weights_value,markP]

theorem valueQ (a : ℕ → ℤ) (i : ℕ) : (shift 3).value a i = markQ a i := by
  simp [shift,Form.value,Form.trial,markQ]
  ring

theorem safeP (r : Pathway a) (i j : ℕ) : markP a j ≠ a i := by
  rw [← valueP]
  exact r.avoids Nat.zero_lt_one j i

theorem safeQ (r : Pathway a) (i j : ℕ) : markQ a j ≠ a i := by
  rw [← valueQ]
  exact r.swap.avoids Nat.zero_lt_one j i

/-- Within a gap every omitted trial is explained by a completed mark. -/
theorem covered (r : Pathway a) (p : Pending a i u)
    (hk : 0<k) (hi : a i+k<a (i+1)) :
    u.testBit (k-1)=true ∨ ∃ j<i, markP a j=a i+k := by
  rw [p k hk]
  by_contra! no
  have lo : a i<a i+k := by omega
  have fp := weights_forward (u:=1) (v:=1) (hv:=by decide) (by decide)
  refine hi.not_ge (r.least _ _ lo ((fp.allowed r.inc r.pos lo).mpr ?_)
    (((shift_out (t:=3) (by decide)).allowed r.inc lo).mpr ?_))
  · intro j hj
    change j+1<i+1 at hj
    change firstRule.value a j≠_
    rw [valueP]
    exact no.2 j (by omega)
  intro j hj
  change j+1<i+1 at hj
  rw [valueQ]
  exact no.1 j (by omega)

theorem Pending.clear (p : Pending a i u) (r : Pathway a) (hk : 0<k)
    (e : a (i+1)=a i+k) : u.testBit (k-1)=false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨j,_,v⟩ := (p k hk).mp bad
  exact safeQ r (i+1) j (v.trans e.symm)

theorem take_slot (r : Pathway a) (p : Pending a i u)
    (hk : 0<k) (hi : a i+k≤a (i+1))
    (clear : u.testBit (k-1)=false) (fresh : ∀ j<i, markP a j≠a i+k) :
    a (i+1)=a i+k := by
  by_contra ne
  rcases covered r p hk (lt_of_le_of_ne hi (Ne.symm ne)) with bad|⟨j,h,e⟩
  · simp [clear] at bad
  exact fresh j h e

theorem step_eq (r : Pathway a) (p : Pending a i u)
    (hk : 0<k) (clear : u.testBit (k-1)=false)
    (fresh : ∀ j<i, markP a j≠a i+k)
    (earlier : ∀ t : ℕ, 0<t → t<k →
      u.testBit (t-1)=true ∨ ∃ j<i, markP a j=a i+t) :
    a (i+1)=a i+k := by
  refine take_slot r p hk ?_ clear fresh
  by_contra! small
  let t := (a (i+1)-a i).toNat
  have : a i<a (i+1) := r.inc (by omega)
  have eq : a (i+1)=a i+t := by unfold t; omega
  rcases earlier t (by omega) (by omega) with bad|⟨j,_,e⟩
  · simp [p.clear r (by omega : 0<t) eq] at bad
  exact safeP r (i+1) j (e.trans eq.symm)

end Greedy.Mixed.Exact
