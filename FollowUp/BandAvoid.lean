module

public import FollowUp.BandPatterns

/-!
# Avoidance of a destination residue class

After normalizing the first term modulo p, the sum can still move by
a multiple of kp. Only the multiplier modulo l matters, where q divides
kp*l. The two words in the last check are made by repeated doubling.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bands
open Finset

def Avoids (k p w q d : ℕ) : Prop :=
  ∀ x y, w.testBit (x % p) = true → (run p w x y).card = k →
    d.testBit ((∑ z ∈ run p w x y, z) % q) = false

/-- The data l, u, v and h may be chosen separately for each pair of periods. -/
def separated (s hits q d l u v h : ℕ) : Bool :=
  0 < l && s*l % q == 0 && l ≤ bits u && h + s*l ≤ q*bits v &&
  hits < bits h && (grow s hits u &&& grow q d v) == 0

theorem rephase {s l q : ℕ} (e : s*l % q = 0) (r t : ℕ) :
    (r+s*t)%q = (r+s*(t%l))%q := by
  calc
    _ = (r+s*(t%l + l*(t/l)))%q := by rw [Nat.mod_add_div]
    _ = (r+s*(t%l)+s*l*(t/l))%q := by ring_nf
    _ = _ := by
      rw [Nat.add_mod,Nat.mul_mod (s*l),e,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

theorem separated_excludes {s hits q d l u v h : ℕ}
    (hd : d < bits q) (e : separated s hits q d l u v h = true)
    {r : ℕ} (hr : hits.testBit r = true) (t : ℕ) : d.testBit ((r+s*t)%q) = false := by
  simp only [separated,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨hl,he⟩,hu⟩,hv⟩,hh⟩,avoid⟩ := e
  rw [rephase he]
  by_contra! hc
  have lt := Nat.mod_lt t hl
  have ht := grow_has hr s u (t%l) (lt_of_lt_of_le lt hu)
  have rh : r < h := by
    by_contra! bad
    rw [clear_high hh bad] at hr
    contradiction
  have limit : r+s*(t%l) < q*bits v := by
    have := Nat.mul_le_mul_left s lt.le
    omega
  have hd' := (grow_mem hd v).mpr ⟨limit,Bool.eq_true_of_not_eq_false hc⟩
  have bad := congrArg (fun a : ℕ => a.testBit (r+s*(t%l))) avoid
  simp only [Nat.testBit_and,ht,hd',Bool.and_self,Nat.zero_testBit] at bad
  contradiction

theorem covers_avoids {k p w q d hits l u v h : ℕ}
    (hc : Covers k p w hits) (hd : d < bits q)
    (e : separated (k*p) hits q d l u v h = true) : Avoids k p w q d := by
  intro x y hx hy
  obtain ⟨r,hr,sm⟩ := hc x y hx hy
  rw [sm]
  exact separated_excludes hd e hr _

end Greedy.Bands
