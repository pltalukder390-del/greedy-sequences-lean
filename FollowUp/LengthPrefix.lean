module

public import FollowUp.LengthTheorem

/-!
# Exact initial agreement when the second length is odd
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LongPair
open Several Successive Finset
open Thirds (seq)

variable {a : ℕ → ℤ} {s m : ℕ} {x : ℤ}

theorem short_sum (a : ℕ → ℤ) (i : ℕ) :
    (consecutive 2).value a i=pair a i := by
  simp [consecutive,pair,Form.value,Form.trial]

theorem side_of_run (h : Run (consecutive 2) (consecutive s) a) : Side a := by
  refine ⟨h.pos,h.inc,fun i j => ?_⟩
  rw [← short_sum]
  exact h.avoids (is_rule (r:=2) le_rfl).wide _ _

theorem before_sum (hs : 2 ≤ s) (h : Run (consecutive 2) (consecutive s) a) :
    Pure a ((consecutive s).value a 0-1) := by
  rintro y lt ⟨pos,no,out⟩
  have f := is_rule (r:=2) le_rfl
  have g := is_rule hs
  rcases h.cover f g pos no with ⟨i,z⟩|⟨i,z⟩
  · exact out ⟨i,(short_sum a i).symm.trans z⟩
  have := (g.ordered h.inc).monotone (Nat.zero_le i)
  omega

theorem first_sum (hs : 2 ≤ s) (h : Run (consecutive 2) (consecutive s) a) :
    (consecutive s).value a 0=total seq s := by
  have le := (is_rule hs).forward.above a h.pos 0 _ (h.pos (0+(consecutive s).d))
  change a (0+(consecutive s).d) < (consecutive s).value a 0 at le
  simp only [consecutive,zero_add] at le
  rw [eval (by omega),total]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [zero_add]
  have lt := h.inc.monotone (show i ≤ s-1 by omega)
  apply (side_of_run h).pure (before_sum hs h)
  change a (s-1) < (consecutive s).value a 0 at le
  omega

theorem agree_below (hs : 2 ≤ s) (h : Run (consecutive 2) (consecutive s) a)
    (pos : 0 < x) (lt : x < total seq s) : Occurs a x ↔ ¬3 ∣ x := by
  rw [← first_sum hs h] at lt
  have t {n : ℕ} := (side_of_run h).pure (n:=n) (before_sum hs h)
  constructor
  · rintro ⟨i,rfl⟩
    rw [t (n:=i) (by omega)]
    exact ((Thirds.occurs _).mp ⟨i,rfl⟩).2
  intro div
  by_contra no
  have o : Occurs (pair a) x := by
    by_contra notOut
    exact before_sum hs h _ (by omega) ⟨pos,no,notOut⟩
  obtain ⟨i,eq⟩ := o
  unfold pair at eq
  have := h.pos i
  have := h.pos (i+1)
  have ti := t (n:=i) (by omega)
  have tj := t (n:=i+1) (by omega)
  rw [ti,tj] at eq
  have v := seq_sum i
  unfold pair at v
  omega

theorem odd_total (m : ℕ) : total seq (2*m+1)=3*(m:ℤ)*(m+1)+1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+1+1 by omega,total_step,total_step,ih,add_assoc]
    have v := seq_sum (2*m+1)
    unfold pair at v
    rw [v]
    push_cast
    ring

theorem first_change (hm : 0 < m) (h : Run (consecutive 2) (consecutive (2*m+1)) a) :
    let z := 3*(m:ℤ)*(m+1)+1
    (∀ x : ℤ, 0 < x → x < z → (Occurs a x ↔ Occurs seq x)) ∧
    Occurs seq z ∧ ¬ Occurs a z := by
  have hs : 2 ≤ 2*m+1 := by omega
  have e := (first_sum hs h).trans (odd_total m)
  dsimp only
  refine ⟨fun y pos lt => ?_,?_,h.swap.omit (is_rule hs).forward ⟨0,e⟩⟩
  · rw [Thirds.occurs,and_iff_right pos]
    exact agree_below hs h pos (by rwa [odd_total])
  rw [Thirds.occurs]
  rw [mul_assoc]
  have : 0 ≤ (m:ℤ)*(m+1) := by positivity
  omega

end Greedy.LongPair
