module

public import FollowUp.Nonautomatic
public import FollowUp.PeriodicDFA
public import FollowUp.DecimalTheorem

/-!
# Two indispensable rules and no automatic base

For each pair of odd multipliers incomparable under divisibility we
obtain a unique greedy run. Each rule has an entire arithmetic
progression of exclusive outputs and the two coefficient sums have no
equal positive powers. The main conclusion concerns membership itself.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.TwoScales
open Several

variable {p q : ℕ} {a : ℕ → ℤ}

theorem positive (op : Odd p) : Positive (rule p op) :=
  ⟨Nat.zero_lt_one,by change (0:ℤ) < ↑(2*p); have := op.pos; omega,
    by change (0:ℤ) < ↑(2*p); have := op.pos; omega,fun _ _ => Int.natCast_nonneg _⟩

theorem independent (op : Odd p) (oq : Odd q) (ne : p ≠ q) :
    ¬ Dilations.CommonBase (4*p) (4*q) := by
  rintro ⟨b,i,j,_,hi,hj,ei,ej⟩
  apply no_equal_powers op oq ne hj i
  rw [← ei,← ej,← pow_mul,← pow_mul,mul_comm]

def witness (p q n : ℕ) := 2*p*(1+8*(q*(1+2*n)))

theorem Pair.stream (h : Pair p q a) (r : ¬ q ∣ p) (n : ℕ) :
    Output (rule p h.left) a ↑(witness p q n) ∧
    ¬ Output (rule q h.right) a ↑(witness p q n) := by
  refine ⟨h.seed_out (h.right.mul (odd_step n)),?_⟩
  intro o
  obtain ⟨z,_,e,_⟩ := h.swap.factor o
  unfold witness at e
  rw [mul_assoc,mul_assoc] at e
  have d : q ∣ p*(1+8*(q*(1+2*n))) := ⟨z,by omega⟩
  rw [mul_add,mul_one] at d
  exact r ((Nat.dvd_add_iff_left (show q ∣ p*(8*(q*(1+2*n))) from
    ⟨p*8*(1+2*n),by ring⟩)).mpr d)

theorem Pair.essential (h : Pair p q a) (r : ¬ q ∣ p) :
    Essential (rule p h.left) (rule q h.right) a := by
  intro B
  have pp := h.left.pos
  have big := Nat.le_mul_of_pos_left (1+2*B.toNat) h.right.pos
  have le := Nat.le_mul_of_pos_left (1+8*(q*(1+2*B.toNat))) (show 0 < 2*p by omega)
  refine ⟨_,?_,h.stream r B.toNat⟩
  unfold witness
  omega

theorem Pair.not_periodic (h : Pair p q a) (l : ¬ p ∣ q) (r : ¬ q ∣ p) :
    ¬ Trap.Eventual (fun n => Occurs a n) :=
  fun e => h.nonautomatic l r 2 (e.automatic (by decide))

theorem incomparable (op : Odd p) (oq : Odd q) (l : ¬ p ∣ q) (r : ¬ q ∣ p) :
    let F := rule p op
    let G := rule q oq
    Positive F ∧ Positive G ∧ F ≠ G ∧ F.slope = 4*(p:ℤ) ∧ G.slope = 4*(q:ℤ) ∧
      4*p+4*q < 4*p*(4*q) ∧ ¬ Dilations.CommonBase (4*p) (4*q) ∧
      (∃! a, Run F G a) ∧
      ∀ a, Run F G a → Essential F G a ∧ Essential G F a ∧
        ¬ F.Run a ∧ ¬ G.Run a ∧ (∀ j, a (j+1)-a j ≤ 2) ∧
        ¬ Trap.Eventual (fun x => Occurs a x) ∧
        ∀ b, ¬ Automatic b (fun x => Occurs a x) := by
  dsimp only
  have pp := op.pos
  have pq := oq.pos
  have ne : p ≠ q := fun e => l (e ▸ dvd_refl p)
  refine ⟨positive op,positive oq,?_,slope op,slope oq,
    Dilations.subcritical (by omega) (by omega),independent op oq ne,?_,?_⟩
  · intro e
    have := congrArg Form.slope e
    rw [slope,slope] at this
    omega
  · obtain ⟨a,h⟩ := exists_pair op oq
    exact ⟨a,h.run,fun _ u => u.unique h.run⟩
  intro a u
  have h : Pair p q a := ⟨op,oq,u⟩
  have f := h.essential r
  have g := h.swap.essential l
  exact ⟨f,g,g.changes u.swap (admissible oq).forward (positive op),
    f.changes u (admissible op).forward (positive oq),h.short,
    h.not_periodic l r,h.nonautomatic l r⟩

theorem sums_12_20 {a : ℕ → ℤ}
    (h : Run (weights 6 6 (by decide)) (weights 10 10 (by decide)) a)
    (b : ℕ) : ¬ Automatic b (fun x => Occurs a x) :=
  (show Pair 3 5 a from ⟨by decide,by decide,h⟩).nonautomatic (by decide) (by decide) b

theorem sums_36_60 {a : ℕ → ℤ}
    (h : Run (weights 18 18 (by decide)) (weights 30 30 (by decide)) a)
    (b : ℕ) : ¬ Automatic b (fun x => Occurs a x) :=
  (show Pair 9 15 a from ⟨by decide,by decide,h⟩).nonautomatic (by decide) (by decide) b

end Greedy.TwoScales
