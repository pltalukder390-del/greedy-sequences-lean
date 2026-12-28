module

public import Conjectures.Traps.Tails
public import Conjectures.Traps.Depth

/-!
# Only N candidate periods are needed for an N-state machine

Some period has the form d*b^(N*N), with d between 1 and N.
The power of the base is a safe bound, not a running-time claim.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Trap

def Differs (b : ℕ) (P : ℕ → Prop) (z : ℕ × ℕ) (k : ℕ) : Prop :=
  ∃ r < b^k, ¬ (P (b^k*z.1+r) ↔ P (b^k*z.2+r))

def PeriodFrom (P : ℕ → Prop) (t p : ℕ) : Prop := ∀ x ≥ t, P x ↔ P (x+p)

variable {σ : Type} {b : ℕ} {key : ℕ → σ} {P : ℕ → Prop} {t p : ℕ}

theorem Reads.differences (h : Reads b key P) :
    DepthModel (fun z : ℕ × ℕ => (key z.1,key z.2)) (Differs b P) := by
  constructor
  · intro x y eq k
    have hx : key x.1 = key y.1 := congrArg Prod.fst eq
    have hy : key x.2 = key y.2 := congrArg Prod.snd eq
    unfold Differs
    apply exists_congr
    intro r
    apply and_congr_right
    intro hr
    rw [h.out _ _ (h.block hx hr),h.out _ _ (h.block hy hr)]
  rintro x k ⟨r,hr,bad⟩
  obtain ⟨i,hi,s,hs,eq⟩ := decompose h.radix hr
  refine ⟨(b*x.1+i,b*x.2+i),⟨s,hs,?_⟩,?_⟩
  · simpa only [eq]
  rintro j ⟨u,hu,hu'⟩
  obtain ⟨lt,same⟩ := append_digit hi hu
  exact ⟨_,lt,by simpa only [same] using hu'⟩

theorem PeriodFrom.reduce (per : PeriodFrom P t p) {x : ℕ} (hx : t ≤ x) (r : ℕ) :
    P (x+r) ↔ P (x+r%p) := by
  have rep (u : ℕ) : P (x+r%p+p*u) ↔ P (x+r%p) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,← per _ (by omega)]
      exact ih
  have e := rep (r/p)
  rwa [Nat.add_assoc,Nat.mod_add_div] at e

/-- Endpoint of the infinite family of eventually good scales. -/
theorem no_late_diff (h : Reads b key P) (per : PeriodFrom P t p) (hp : 0 < p)
    {u d : ℕ} (hu : t ≤ u) (dup : key u = key (u+d)) {x : ℕ} (hx : u ≤ x)
    (k : ℕ) (hk : p ≤ k) : ¬ Differs b P (x,x+d) k := by
  have large := (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left h.radix k)
  have high : t ≤ b^k*u := hu.trans (Nat.le_mul_of_pos_left _ (by omega))
  have high' : t ≤ b^k*(u+d) := high.trans (Nat.mul_le_mul_left _ (by omega))
  rintro ⟨r,hr,bad⟩
  let y := b^k*(x-u)+r
  have hy : y%p < b^k := (Nat.mod_lt _ hp).trans (by omega)
  have match0 := h.out _ _ (h.block dup hy)
  apply bad
  change P (b^k*x+r) ↔ P (b^k*(x+d)+r)
  have e₁ : b^k*u+y = b^k*x+r := by
    unfold y
    rw [← Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le hx]
  have e₂ : b^k*(u+d)+y = b^k*(x+d)+r := by
    rw [mul_add,mul_add (b^k) x]
    omega
  rw [← e₁,← e₂,per.reduce high,per.reduce high']
  exact match0

theorem repeated [Fintype σ] (key : ℕ → σ) (t : ℕ) :
    ∃ u d, t ≤ u ∧ 0 < d ∧ d ≤ Fintype.card σ ∧ key u = key (u+d) := by
  obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card σ+1) => key (t+i.val)) (by simp)
  have from_pair (x y : Fin (Fintype.card σ+1)) (lt : x < y)
      (eq : key (t+x.val) = key (t+y.val)) :
      ∃ u d, t ≤ u ∧ 0 < d ∧ d ≤ Fintype.card σ ∧ key u = key (u+d) := by
    have hx : x.val < y.val := lt
    exact ⟨t+x.val,y.val-x.val,by omega,by omega,by omega,by
      rw [show t + x.val + (y.val-x.val) = t + y.val by omega]; exact eq⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact from_pair _ _ lt he
  exact from_pair _ _ gt he.symm

theorem Reads.small_period [Fintype σ] (h : Reads b key P) (per : Eventual P)
    {L : ℕ} (hl : Fintype.card σ * Fintype.card σ ≤ L) :
    ∃ d, 0 < d ∧ d ≤ Fintype.card σ ∧ ∃ t, PeriodFrom P t (b^L*d) := by
  classical
  obtain ⟨t,p,hp,hper⟩ := per
  obtain ⟨u,d,hu,hd,le,dup⟩ := repeated key t
  refine ⟨d,hd,le,b^L*u,fun n hn => ?_⟩
  have pos : 0 < b^L := pow_pos (by have := h.radix; omega) _
  let x := n/b^L
  have hx : u ≤ x := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact hn)
  by_contra bad
  have err : Differs b P (x,x+d) L := by
    refine ⟨n%b^L,Nat.mod_lt _ pos,?_⟩
    change ¬ (P (b^L*x+n%b^L) ↔ P (b^L*(x+d)+n%b^L))
    unfold x
    rw [mul_add,add_right_comm _ (b^L*d),Nat.div_add_mod]
    exact bad
  have lt := h.differences.last err ⟨p,no_late_diff h hper hp hu dup hx⟩
  rw [Fintype.card_prod] at lt
  omega

end Greedy.Trap
