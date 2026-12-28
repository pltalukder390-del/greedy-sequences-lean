module

public import Conjectures.Traps.Periods

/-!
# Locating errors in a base-b tree

With L states, a predicate with finite support vanishes above b^L.
Any failure beyond A>0 already has a witness below A*b^L.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Trap

def Hits (b : ℕ) (P : ℕ → Prop) (x k : ℕ) : Prop :=
  ∃ r < b^k, P (b^k*x+r)

variable {σ : Type} {b A L : ℕ} {key : ℕ → σ} {P : ℕ → Prop}

theorem Reads.hits (h : Reads b key P) : DepthModel key (Hits b P) := by
  constructor
  · intro x y e k
    unfold Hits
    apply exists_congr
    intro r
    apply and_congr_right
    intro hr
    exact h.out _ _ (h.block e hr)
  rintro x k ⟨r,hr,hp⟩
  obtain ⟨i,hi,s,hs,e⟩ := decompose h.radix hr
  refine ⟨b*x+i,⟨s,hs,by rw [e]; exact hp⟩,?_⟩
  rintro j ⟨u,hu,p⟩
  obtain ⟨lt,eq⟩ := append_digit hi hu
  exact ⟨_,lt,by rwa [← eq]⟩

theorem leading (hb : 2 ≤ b) (ha : 0 < A) {n : ℕ} (hn : A ≤ n) :
    ∃ m k, A ≤ m ∧ m < b*A ∧ ∃ r < b^k, n = b^k*m+r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hi : n < b*A
    · exact ⟨n,0,hn,hi,0,by simp,by simp⟩
    have pos : 0 < b := by omega
    have ge : A ≤ n/b := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; omega)
    obtain ⟨m,k,lo,high,r,hr,e⟩ := ih _ (Nat.div_lt_self (by omega) hb) ge
    have hr' : b*r+n%b < b^(k+1) := by
      rw [pow_succ']
      have strong := Nat.mul_le_mul_left b hr
      rw [Nat.mul_succ] at strong
      have := Nat.mod_lt n pos
      omega
    refine ⟨m,k+1,lo,high,_,hr',?_⟩
    calc
      _ = b*(n/b)+n%b := (Nat.div_add_mod _ _).symm
      _ = _ := by rw [e,pow_succ]; ring

theorem prefix_lt {m k r : ℕ} (hm : m < b*A) (hr : r < b^k) :
    b^k*m+r < b^(k+1)*A := by
  rw [pow_succ,mul_assoc]
  have h := Nat.mul_le_mul_left (b^k) hm
  rw [Nat.mul_succ] at h
  omega

theorem Reads.finite_support [Fintype σ] (h : Reads b key P) (cap : Fintype.card σ ≤ L)
    (tail : ∃ T, ∀ n ≥ T, ¬ P n) : ∀ n ≥ b^L, ¬ P n := by
  obtain ⟨T,stop⟩ := tail
  intro n hn bad
  have hb := h.radix
  have pos : 0 < b := by omega
  obtain ⟨m,k,lo,hi,r,hr,eq⟩ := leading hb (A := 1) (by omega)
    (show 1 ≤ n from (pow_pos pos L).trans_le hn)
  have hit : Hits b P m k := ⟨r,hr,eq ▸ bad⟩
  have lim : ∀ j ≥ T, ¬ Hits b P m j := by
    rintro j hj ⟨u,hu,seen⟩
    have large := (Nat.lt_two_pow_self (n := j)).trans_le (Nat.pow_le_pow_left hb j)
    have gt := Nat.le_mul_of_pos_right (b^j) lo
    exact stop _ (by omega) seen
  have hk := h.hits.last hit ⟨T,lim⟩
  have gt := prefix_lt hi hr
  rw [mul_one] at gt
  have big := Nat.pow_le_pow_right pos (show k+1 ≤ L by omega)
  omega

theorem Reads.test_range [Fintype σ] (h : Reads b key P) (cap : Fintype.card σ ≤ L)
    (ha : 0 < A) (test : ∀ n, A ≤ n → n < b^L*A → ¬ P n) :
    ∀ n ≥ A, ¬ P n := by
  intro n hn bad
  obtain ⟨m,k,lo,hi,r,hr,eq⟩ := leading h.radix ha hn
  have hit : Hits b P m k := ⟨r,hr,eq ▸ bad⟩
  obtain ⟨j,hj,u,hu,seen⟩ := h.hits.first ⟨_,hit⟩
  have pos : 0 < b := by have := h.radix; omega
  have ge := lo.trans (Nat.le_mul_of_pos_left _ (pow_pos pos j))
  have lt := (prefix_lt hi hu).trans_le (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right pos (show j+1 ≤ L by omega)))
  exact test _ (by omega) lt seen

end Greedy.Trap
