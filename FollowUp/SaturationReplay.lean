module

public import FollowUp.SaturationReduce

/-!
# A global table of completed values suffices for every earlier test
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def checkStep (b : ℕ → ℤ) (n B i : ℕ) : Bool :=
  if i < n then decide (
    0 < b i ∧ b i < b (i+1) ∧ B.testBit (b (i+1)).toNat = false ∧
    ∀ s < (b (i+1)-b i).toNat, 0 < s → B.testBit (b i+s).toNat = true)
  else true

variable {L : List Form} {b : ℕ → ℤ} {n B d : ℕ}

theorem checked_of_table (room : n ≤ 2^d) (first : b 0 = 1)
    (u : allTrue (checkStep b n B) d 0 = true) : Checked b (fun _ => B) n := by
  refine ⟨first,?_⟩
  intro i hi
  have := all_true _ _ _ u i (by omega) (by omega)
  rwa [checkStep,ite_eq_left hi,decide_eq_true_eq] at this

theorem rising (c : Checked b (fun _ => B) n) {i j : ℕ} (l : i ≤ j) (u : j ≤ n) :
    b i ≤ b j := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]
    exact (ih (by omega) (by omega)).trans (c.2 j (by omega)).2.1.le

theorem tested_global (p : ∀ F ∈ L, Positive F) (pos : ∀ i, 0 < b i)
    (room : n ≤ 2^d) (ok : combine (marksBefore L b n) d 0 = B)
    (c : Checked b (fun _ => B) n) : Tested L b n := by
  refine ⟨c.1,?_⟩
  intro i hi
  obtain ⟨l,t,h,u⟩ := c.2 i hi
  refine ⟨t,?_,?_⟩
  · intro F f j _ lj e
    have bad := (global_bit _ _ room ok (l.trans t)).mpr ⟨F,f,j,by omega,e⟩
    rw [bad] at h
    contradiction
  intro s hs hp clear
  obtain ⟨F,f,j,r,e⟩ :=
    (global_bit _ _ room ok (show 0 < b i+s by omega)).mp (u s hs hp)
  have lt : b (j+F.d) < F.value b j := (p F f).above pos j (pos _)
  have start : j+F.d < i+1 := by
    by_contra! le
    have := rising c le (by omega)
    omega
  exact clear F f j (by omega) start e

def unpack (u : ℕ) (bits i : ℕ) : ℕ := ((u >>> (i*bits)) % (2^bits)) + 1

def readCode (u bits : ℕ) (i : ℕ) : ℤ := unpack u bits i

theorem read_pos (u bits i : ℕ) : 0 < readCode u bits i := by
  unfold readCode unpack
  omega

end Greedy.Saturation
