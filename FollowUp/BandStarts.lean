module

public import FollowUp.BandDilate

/-!
# Witnesses for the next terms of an increasing sequence

A pattern is a list of positive gaps. To certify a gap g we check that
the position at distance g is occupied and all strictly intermediate
positions are vacant. Bit operations perform these tests for every
possible start in parallel.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def noEarly (k w : ℕ) : ℕ → ℕ
  | 0 => 0
  | g+1 => (w >>> (k*(g+1))) ||| noEarly k w g

theorem noEarly_has {k w i g t : ℕ} (ht : 0 < t) (hle : t ≤ g)
    (h : w.testBit (k*(i+t)) = true) : (noEarly k w g).testBit (k*i) = true := by
  induction g with
  | zero => omega
  | succ g ih =>
    rw [noEarly, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight]
    by_cases e : t = g + 1
    · left
      rw [← e, Nat.add_comm, ← Nat.mul_add]
      exact h
    exact Or.inr (ih (by omega))

def starts (k w : ℕ) : List ℕ → ℕ
  | [] => w
  | g::L => if g = 0 then 0 else
      strip w (noEarly k w (g-1)) &&& (starts k w L >>> (k*g))

def offset : List ℕ → ℕ
  | [] => 0
  | g::L => offset L + (L.length + 1)*g

theorem starts_head {k w i : ℕ} {L : List ℕ}
    (h : (starts k w L).testBit (k*i) = true) : w.testBit (k*i) = true := by
  cases L with
  | nil => exact h
  | cons g L =>
    by_cases e : g = 0
    · simp [starts,e] at h
    rw [starts,ite_eq_right e,Nat.testBit_and,Bool.and_eq_true,strip_mem] at h
    exact h.1.1

theorem starts_step {k w i g : ℕ} {L : List ℕ}
    (h : (starts k w (g::L)).testBit (k*i) = true) :
    0 < g ∧ (starts k w L).testBit (k*(i+g)) = true ∧
      ∀ t : ℕ, 0 < t → t < g → w.testBit (k*(i+t)) = false := by
  by_cases e : g = 0
  · simp [starts,e] at h
  rw [starts,ite_eq_right e,Nat.testBit_and,Bool.and_eq_true,strip_mem,
    Nat.testBit_shiftRight,Nat.add_comm (k*g),← Nat.mul_add] at h
  refine ⟨by omega,h.2,fun t ht lt => ?_⟩
  by_contra! hc
  have hp := noEarly_has (g := g-1) ht (by omega) (Bool.eq_true_of_not_eq_false hc)
  exact Bool.noConfusion (h.1.2.symm.trans hp)

/-- Members of the periodic set in the closed interval [x,y]. -/
def run (p w x y : ℕ) : Finset ℕ :=
  (Icc x y).filter fun i => w.testBit (i % p)

theorem mem_run {p w x y i : ℕ} :
    i ∈ run p w x y ↔ (x ≤ i ∧ i ≤ y) ∧ w.testBit (i % p) = true := by
  simp only [run,mem_filter,mem_Icc]

theorem run_split {p w x y g : ℕ} (hg : 0 < g) (hy : x+g ≤ y)
    (hx : w.testBit (x % p) = true)
    (he : ∀ t : ℕ, 0 < t → t < g → w.testBit ((x+t) % p) = false) :
    run p w x y = insert x (run p w (x+g) y) := by
  ext z
  rw [mem_insert,mem_run,mem_run]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    by_cases le : x+g ≤ z
    · exact Or.inr ⟨⟨le,h₂⟩,h₃⟩
    left
    by_contra ne
    have hz := he (z-x) (by omega) (by omega)
    rw [Nat.add_sub_of_le h₁,h₃] at hz
    contradiction
  rintro (rfl|⟨⟨l,r⟩,h⟩)
  · exact ⟨⟨le_rfl,by omega⟩,hx⟩
  exact ⟨⟨by omega,r⟩,h⟩

theorem mod_add_same {x i p : ℕ} (h : x%p = i%p) (t : ℕ) :
    (x+t)%p = (i+t)%p := by
  rw [Nat.add_mod x,Nat.add_mod i,h]

/-- Every accepted trajectory produces a full interval of the periodic set.
The actual starting point x can be in any period. -/
theorem starts_realize {k f p w x i : ℕ} {L : List ℕ} (hk : 0 < k) (hp : p ≤ bits f)
    (hx : x%p = i%p) (h : (starts k (tape k f p w) L).testBit (k*i) = true) :
    ∃ y, x ≤ y ∧ (run p w x y).card = L.length+1 ∧
      (∑ z ∈ run p w x y, z) = (L.length+1)*x + offset L := by
  induction L generalizing i x with
  | nil =>
    have hw := ((tape_bit hk hp w i).mp (starts_head h)).2
    rw [← hx] at hw
    have e : run p w x x = {x} := by simp [run,hw]
    exact ⟨x,le_rfl,by simp [e],by simp [e,offset]⟩
  | cons g L ih =>
    have hw := ((tape_bit hk hp w i).mp (starts_head h)).2
    rw [← hx] at hw
    obtain ⟨hg,tail,blank⟩ := starts_step h
    have hb := ((tape_bit hk hp w (i+g)).mp (starts_head tail)).1
    obtain ⟨y,hy,cn,sm⟩ := ih (mod_add_same hx g) tail
    have e : run p w x y = insert x (run p w (x+g) y) := by
      refine run_split hg hy hw (fun t ht lt => ?_)
      rw [mod_add_same hx t]
      by_contra! hn
      have ht' := (tape_bit hk hp w (i+t)).mpr ⟨by omega,Bool.eq_true_of_not_eq_false hn⟩
      exact Bool.noConfusion ((blank t ht lt).symm.trans ht')
    have ne : x ∉ run p w (x+g) y := fun h' => by
      have := (mem_run.mp h').1.1
      omega
    refine ⟨y,by omega,?_,?_⟩
    · rw [e,card_insert_of_notMem ne,cn,List.length_cons]
    rw [e,sum_insert ne,sm,List.length_cons,offset]
    ring

/-- A left endpoint and a cardinality determine a unique run as a set. -/
theorem run_eq {p w x y z : ℕ} (h : (run p w x y).card = (run p w x z).card) :
    run p w x y = run p w x z := by
  rcases Nat.le_total y z with le|le
  · apply eq_of_subset_of_card_le _ h.ge
    intro a ha
    obtain ⟨⟨l,r⟩,hw⟩ := mem_run.mp ha
    exact mem_run.mpr ⟨⟨l,le_trans r le⟩,hw⟩
  symm
  apply eq_of_subset_of_card_le _ h.le
  intro a ha
  obtain ⟨⟨l,r⟩,hw⟩ := mem_run.mp ha
  exact mem_run.mpr ⟨⟨l,le_trans r le⟩,hw⟩

end Greedy.Bands
