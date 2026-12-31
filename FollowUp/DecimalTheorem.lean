module

public import FollowUp.DecimalAuto
public import FollowUp.Independent

/-!
# Counterexamples with two positive primitive indispensable rules

The coefficient sums are 10 and 100m, where m = 3 + 3700k. The two
exclusive output sets both contain complete infinite arithmetic
progressions. In particular deleting either rule changes the sequence,
and this cannot be explained by a finite number of initial windows.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Several

def Essential (F G : Form) (a : ℕ → ℤ) : Prop :=
  ∀ B : ℤ, ∃ x : ℤ, B < x ∧ Output F a x ∧ ¬ Output G a x

theorem Essential.changes {F G : Form} {a : ℕ → ℤ}
    (e : Essential F G a) (h : Run F G a) (p : Forward F) (q : Positive G) :
    ¬ G.Run a := by
  intro r
  obtain ⟨x,hx,u,v⟩ := e 0
  exact v ((q.holes r hx).mp (h.omit p u))

end Greedy.Several

namespace Greedy.Decimal
open Several

variable {m : ℕ} {a : ℕ → ℤ}

def parameter (k : ℕ) : ℕ := 3+3700*k

theorem residue (k : ℕ) : parameter k % 100 = 3 := by unfold parameter; omega

theorem positiveF : Positive F :=
  ⟨Nat.zero_lt_one,by change (0:ℤ) < (3:ℕ); decide,
    by change (0:ℤ) < (7:ℕ); decide,fun _ _ => Int.natCast_nonneg _⟩

theorem positiveG (p : 0 < m) : Positive (G m) :=
  ⟨Nat.zero_lt_one,by change (0:ℤ) < ↑(100*m-37); omega,
    by change (0:ℤ) < ↑(37:ℕ); decide,fun _ _ => Int.natCast_nonneg _⟩

theorem primitiveG (k : ℕ) : Nat.Coprime (100*parameter k-37) 37 := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
  rw [show (100*parameter k-37)%37 = 4 by unfold parameter; omega]
  decide

theorem slopes (p : 0 < m) : F.slope = 10 ∧ (G m).slope = ↑(100*m) := by
  rw [F,G,weights_slope,weights_slope]
  constructor <;> omega

theorem independent (hm : m%10 = 3) : ¬ Dilations.CommonBase 10 (100*m) := by
  rintro ⟨b,i,j,_,hi,_,ei,ej⟩
  have one := Dilations.single_exponent (t := 5) (by decide) hi ei
  rw [one,pow_one] at ei
  subst b
  have big : 3 ≤ j := by
    by_contra bad
    have up := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show j ≤ 2 by omega)
    norm_num at up
    omega
  have d : 1000 ∣ 100*m := ej ▸ (pow_dvd_pow (10:ℕ) big)
  omega

theorem second_stream (hm : m%100 = 3) (h : Process m a) (k : ℕ) :
    Output (G m) a (100*((m:ℤ)*(100*k+9))+37) ∧
      ¬ Output F a (100*((m:ℤ)*(100*k+9))+37) := by
  have hm' : m%10 = 3 := by omega
  have p : 0 < m := by omega
  let x := (100:ℤ)*k+9
  have hx : 0 < x := by unfold x; omega
  have mod : ((m:ℤ)*x)%100 = 27 := by
    rw [Int.mul_emod,show (m:ℤ)%100 = 3 by omega,show x%100 = 9 by unfold x; omega]
    decide
  have big : 0 < (m:ℤ)*x := by positivity
  let z := ((m:ℤ)*x)/10
  have d : Duo a z := by
    apply duo p h <;> try unfold End
    all_goals unfold z; omega
  have e : (m:ℤ)*x = 10*z+7 := by unfold z; omega
  refine (exclusive_iff hm' h).mpr ⟨x,hx,?_,rfl⟩
  rw [e]
  exact h.omit forwardF (out7 h d)

theorem indispensable (hm : m%100 = 3) (h : Process m a) :
    Essential F (G m) a ∧ Essential (G m) F a := by
  constructor
  · intro B
    exact ⟨_,by show B < 100*(B.toNat:ℤ)+17; omega,first_stream (by omega) h B.toNat⟩
  intro B
  have larger := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ m by omega)
    (show (0:ℤ) ≤ 100*(B.toNat:ℤ)+9 by omega)
  refine ⟨_,?_,second_stream hm h B.toNat⟩
  omega

/-- All the side conditions, the two changes on deletion, and the
automatic and non-periodic membership predicate, in one statement. -/
theorem essential_family (k : ℕ) :
    let m := parameter k
    Positive F ∧ Positive (G m) ∧ F ≠ G m ∧
    Nat.Coprime 3 7 ∧ Nat.Coprime (100*m-37) 37 ∧
    F.slope = 10 ∧ (G m).slope = ↑(100*m) ∧
    (10:ℕ) + 100*m < 10*(100*m) ∧ ¬ Dilations.CommonBase 10 (100*m) ∧
    (∃! a, Process m a) ∧
    ∀ a, Process m a → Essential F (G m) a ∧ Essential (G m) F a ∧
      ¬ F.Run a ∧ ¬ (G m).Run a ∧ ¬ Trap.Eventual (fun n => Occurs a n) ∧
      Automatic 10 (fun n => Occurs a n) := by
  let m := parameter k
  have hm : m%100 = 3 := residue k
  have last : m%10 = 3 := by omega
  have p : 0 < m := by omega
  refine ⟨positiveF,positiveG p,?_,by decide,primitiveG k,(slopes p).1,(slopes p).2,
    ?_,independent last,exists_unique m,?_⟩
  · intro e
    have := congrArg Form.last e
    change ((7:ℕ):ℤ) = ↑(37:ℕ) at this
    omega
  · change 10+100*m < 10*(100*m)
    omega
  intro a h
  obtain ⟨first,second⟩ := indispensable hm h
  exact ⟨first,second,second.changes h.swap (forwardG m) positiveF,
    first.changes h forwardF (positiveG p),not_periodic last h,automatic last h⟩

/-- The concrete primitive pair (3,7) and (263,37). -/
theorem conjecture_4_1_essential :
    Positive F ∧ Positive (G 3) ∧ F ≠ G 3 ∧
    Nat.Coprime 3 7 ∧ Nat.Coprime 263 37 ∧
    F.slope = 10 ∧ (G 3).slope = 300 ∧
    (10:ℕ) + 300 < 10*300 ∧ ¬ Dilations.CommonBase 10 300 ∧
    (∃! a, Process 3 a) ∧
    ∀ a, Process 3 a → Essential F (G 3) a ∧ Essential (G 3) F a ∧
      ¬ F.Run a ∧ ¬ (G 3).Run a ∧ ¬ Trap.Eventual (fun n => Occurs a n) ∧
      Automatic 10 (fun n => Occurs a n) :=
  essential_family 0

end Greedy.Decimal
