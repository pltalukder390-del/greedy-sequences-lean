module

public import Conjectures.Index.Mark

/-!
# A finite coloring cannot determine the aligned blocks

The suffix of width 2^k before 44*2^(l+k) contains the exceptional
index for fixed l and large k. For fixed k and very large l the whole
suffix is already to its right. Two l's with the same putative color
therefore force different answers at corresponding positions.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

variable {a : ℕ → ℤ}

def before (l : ℕ) : ℕ := 44*2^l-1

theorem right (l k : ℕ) : 2^k*before l + 2^k = 44*2^(l+k) := by
  have pos : 0 < 2^l := by positivity
  rw [← Nat.mul_succ,show (before l).succ = 44*2^l by unfold before; omega,pow_add]
  ring

theorem fits {l k : ℕ} (hl : 17 ≤ l) (hk : 19*total l 60 ≤ k) :
    total (l+k) 60 ≤ (2:ℤ)^k := by
  have a := slow l hl k 60
  have b := mul_le_mul_of_nonneg_right hk (by positivity : (0:ℤ) ≤ 2^k)
  apply le_of_mul_le_mul_left (a := 19+(k:ℤ)) _ (by omega)
  have pos : 0 ≤ (2:ℤ)^k := by positivity
  linarith

theorem inside (h : form.Run a) {l k c : ℕ}
    (hl : 2297 ≤ l) (odd : l%2=1) (even : k%2=0)
    (hk : 19*total l 60 ≤ k) (hc : 4*c+20 ≤ k) :
    ∃ r : ℕ, r+c+3 < 2^k ∧
      a (2^k*before l+r+3) = a (2^k*before l+r)+3 := by
  obtain ⟨b,t⟩ := marked h (k := l+k) (by omega) (by omega)
  have loc := t.location
  have hi := fits (by omega : 17 ≤ l) hk
  have lo := large (l+k) (by omega)
  have e := right l k
  rw [show (2:ℤ)^(l+k) = (↑(2^(l+k):ℕ):ℤ) by simp] at loc
  rw [show (2:ℤ)^k = (↑(2^k:ℕ):ℤ) by simp] at hi
  have big := Nat.lt_two_pow_self (n := k)
  have eq : 2^k*before l+(b-2^k*before l) = b := by omega
  exact ⟨b-2^k*before l,by omega,by rw [eq]; exact t.special⟩

theorem outside (h : form.Run a) {l k r : ℕ}
    (hl : 2297 ≤ l) (odd : l%2=1) (even : k%2=0)
    (huge : 4*2^k ≤ l) (hr : r+3 < 2^k) :
    a (2^k*before l+r+3) = a (2^k*before l+r)+4 := by
  obtain ⟨b,t⟩ := marked h (k := l+k) (by omega) (by omega)
  have loc := t.location
  have lo := large (l+k) (by omega)
  have e := right l k
  rw [show (2:ℤ)^(l+k) = (↑(2^(l+k):ℕ):ℤ) by simp] at loc
  exact t.stable _ (by omega) (by omega)

theorem conflict (h : form.Run a) {σ : Type} [Finite σ] (key : ℕ → σ) (c : ℕ) :
    ∃ p q k r : ℕ, key p = key q ∧ r+c+3 < 2^k ∧
      a (2^k*p+r+3) = a (2^k*p+r)+3 ∧ a (2^k*q+r+3) = a (2^k*q+r)+4 := by
  let index := fun i : ℕ => before (2297+2*i)
  obtain ⟨color,hc⟩ := Finite.exists_infinite_fiber (fun i => key (index i))
  have inf := Set.infinite_coe_iff.mp hc
  obtain ⟨i,hi,_⟩ := inf.exists_gt 0
  change key (index i) = color at hi
  let l := 2297+2*i
  let k := 2*((19*total l 60).toNat+4*c+20)
  have even : k%2=0 := by unfold k; omega
  obtain ⟨r,hr,special⟩ := inside h (l := l) (c := c) (by unfold l; omega)
    (by unfold l; omega) even (by unfold k; omega) (by unfold k; omega)
  obtain ⟨j,hj,large_j⟩ := inf.exists_gt (4*2^k)
  change key (index j) = color at hj
  refine ⟨index i,index j,k,r,hi.trans hj.symm,hr,special,?_⟩
  exact outside h (l := 2297+2*j) (by omega) (by omega) even (by omega) (by omega)

end Greedy.Index
