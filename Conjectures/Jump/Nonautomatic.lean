module

public import Conjectures.Jump.Blocks

/-!
# The counterexample has a nonautomatic indicator in every base

The arrival points Y_r satisfy Y_(r+1)-4Y_r=37-15r. A coincidence of
the automaton states for two consecutive blocks would force the block
length to divide a small nonzero multiple of 15.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Jump

variable {a : ℕ → ℤ}

def arrival (r : ℕ) : ℕ := ((224*4^r-32+15*(r:ℤ))/3).toNat

theorem arrival_spec (h : form.Run a) (r : ℕ) :
    3*(arrival r:ℤ) = 224*4^r-32+15*r ∧
    ∀ B : ℕ, B ≤ r → IsFirst a B (arrival r) := by
  obtain ⟨n,hn,_,hy,hg⟩ := jumps h r
  have hp := h.pos n
  have he : (arrival r:ℤ) = a n := by unfold arrival; omega
  refine ⟨by omega,fun B hB => ⟨⟨n,he.symm⟩,?_⟩⟩
  intro z hz hlo
  have := pow_lower r
  apply between (i := n-1) h
  · omega
  · rw [Nat.sub_add_cancel hn]; omega

theorem defect (h : form.Run a) (r : ℕ) :
    (arrival (r+1):ℤ) - 4*(arrival r:ℤ) = 37 - 15*r := by
  have h1 := (arrival_spec h r).1
  have h2 := (arrival_spec h (r+1)).1
  rw [pow_succ] at h2
  omega

theorem nonautomatic (h : form.Run a) (b : ℕ) : ¬ Automatic b (fun n => Occurs a n) := by
  intro ha
  have hb := ha.1
  obtain ⟨σ,fin,key,blocks⟩ := blocks_of_automatic ha
  let : Fintype σ := Fintype.ofFinite σ
  let D := Fintype.card (σ × σ)
  let k := 15*D
  let B := b^k
  have hB : 15*D < B := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb k)
  let state (r : ℕ) := key (arrival r/B)
  have common {r s : ℕ} (hr : B ≤ r) (hs : B ≤ s) (he : state r = state s) :
      (B:ℤ) ∣ (arrival r:ℤ) - arrival s :=
    offset_dvd (by omega : 0 < B) ((arrival_spec h r).2 _ hr) ((arrival_spec h s).2 _ hs)
      (blocks _ _ he k)
  let code : Fin (D+1) → σ × σ := fun j => (state (B+j.val),state (B+j.val+1))
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt code
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self D)
  have hi : i.val ≤ D := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ D := Nat.le_of_lt_succ j.isLt
  have h0 := common (r := B+i.val) (s := B+j.val) (by omega) (by omega) (congrArg Prod.fst he)
  have h1 := common (r := B+i.val+1) (s := B+j.val+1) (by omega) (by omega)
    (congrArg Prod.snd he)
  have hd : (B:ℤ) ∣ 15*((j.val:ℤ)-i.val) := by
    have e := defect h (B+i.val)
    have f := defect h (B+j.val)
    have eq : 15*((j.val:ℤ)-i.val) = (arrival (B+i.val+1):ℤ) - arrival (B+j.val+1) -
        4*((arrival (B+i.val):ℤ)-arrival (B+j.val)) := by omega
    rw [eq]
    exact dvd_sub h1 (dvd_mul_of_dvd_right h0 _)
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  exact hne (Fin.ext (by omega))

end Greedy.Jump
