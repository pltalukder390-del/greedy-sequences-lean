module

public import FollowUp.FactorCount

/-!
# The classical linear bound on factor complexity for automatic words

A word of length n fits inside two consecutive aligned blocks at the
first radix power at least n. Their two starting states and the offset
determine the word. This proof is independent of any particular rules.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Factors

variable {P : ℕ → Prop} {b B n : ℕ}

theorem upper {σ : Type} [Fintype σ] (key : ℕ → σ)
    (same : ∀ x y, key x = key y → word P n x = word P n y) :
    count P n ≤ Fintype.card σ := by
  classical
  let : Fintype (Words P n) := Fintype.ofFinite _
  let g (w : Words P n) := key w.property.choose
  have inj : Function.Injective g := by
    intro x y e
    apply Subtype.ext
    exact x.property.choose_spec.symm.trans ((same _ _ e).trans y.property.choose_spec)
  exact Fintype.card_le_of_injective g inj

theorem first_power (hb : 1 < b) (pn : 0 < n) :
    ∃ k : ℕ, n ≤ b^k ∧ b^k ≤ b*n := by
  have ex : ∃ j, n ≤ b^j := ⟨n,(Nat.lt_pow_self hb).le⟩
  let k := Nat.find ex
  refine ⟨k,Nat.find_spec ex,?_⟩
  by_cases z : k=0
  · rw [z,pow_zero]; exact Nat.mul_pos (by omega) pn
  have small : ¬ n ≤ b^(k-1) := Nat.find_min ex (show k-1<k by omega)
  calc
    b^k = b*b^(k-1) := by conv => lhs; rw [show k=k-1+1 by omega,pow_succ']
    _ ≤ b*n := Nat.mul_le_mul_left _ (by omega)

theorem pair_bound {σ : Type} [Fintype σ] (key : ℕ → σ) (pos : 0 < B) (big : n ≤ B)
    (same : ∀ x y, key x = key y → ∀ r < B, P (B*x+r) ↔ P (B*y+r)) :
    count P n ≤ Fintype.card σ * Fintype.card σ * B := by
  let tag (x : ℕ) : (σ × σ) × Fin B :=
    ((key ((x+1)/B),key ((x+1)/B+1)),⟨(x+1)%B,Nat.mod_lt _ pos⟩)
  rw [← Fintype.card_prod,← Fintype.card_fin B,← Fintype.card_prod]
  apply upper tag
  intro x y e
  have a : key ((x+1)/B) = key ((y+1)/B) := congrArg (fun t => t.1.1) e
  have c : key ((x+1)/B+1) = key ((y+1)/B+1) := congrArg (fun t => t.1.2) e
  have rem : (x+1)%B = (y+1)%B := congrArg (fun t => t.2.val) e
  apply Set.ext
  intro i
  change P (x+1+i.val) ↔ P (y+1+i.val)
  have dx := Nat.div_add_mod (x+1) B
  have dy := Nat.div_add_mod (y+1) B
  have mx := Nat.mod_lt (x+1) pos
  by_cases lt : (x+1)%B+i.val < B
  · have u := same _ _ a _ lt
    rwa [show B*((x+1)/B)+((x+1)%B+i.val)=x+1+i.val by omega,
      show B*((y+1)/B)+((x+1)%B+i.val)=y+1+i.val by omega] at u
  let r := (x+1)%B+i.val-B
  have u := same _ _ c r (by unfold r; omega)
  rwa [mul_add,mul_add,mul_one,show B*((x+1)/B)+B+r=x+1+i.val by unfold r; omega,
    show B*((y+1)/B)+B+r=y+1+i.val by unfold r; omega] at u

theorem automatic_linear (aut : Automatic b P) :
    ∃ K, ∀ n : ℕ, 0 < n → count P n ≤ K*n := by
  classical
  obtain ⟨hb,σ,fin,D,ok⟩ := aut
  let : Fintype σ := Fintype.ofFinite _
  choose w eval using readDigits_surjective hb
  let key (x : ℕ) := D.eval (w x)
  refine ⟨Fintype.card σ * Fintype.card σ * b,?_⟩
  intro n pos
  obtain ⟨k,lo,hi⟩ := first_power hb pos
  rw [mul_assoc _ b n]
  apply le_trans _ (Nat.mul_le_mul_left _ hi)
  apply pair_bound key (by omega) lo
  intro x y e r lt
  obtain ⟨u,_,value⟩ := fixed_suffix hb lt
  have d : D.evalFrom D.start (w x) = D.evalFrom D.start (w y) := e
  rw [← eval x,← eval y,← value,← value,← ok,← ok,
    DFA.mem_accepts,DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append,
    DFA.evalFrom_of_append,d]

end Greedy.Factors
