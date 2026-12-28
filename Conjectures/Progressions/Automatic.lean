module

public import Conjectures.Progressions.Transfer
public import Conjectures.Greedy.Automatic

/-!
# An executable transducer on the original one-based term index

The window includes offset -1. Reading this cell gives the correction
for the book's positive index without a second state or a borrow digit.
A second output computes the bias of the forbidden sum itself.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.AP.Shape

variable {P : Shape} {a : ℕ → ℤ}

theorem delta_formula (h : P.form.Run a) {k : ℕ} (hk : 1 ≤ k) :
    a (k-1) = (((P.s : ℤ)+1)*k-1) / (P.s : ℤ) - P.delta a k := by
  obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
  have hs : (P.s : ℤ) ≠ 0 := by have := P.hs; omega
  have he : ((P.s : ℤ)+1)*(↑(i+1):ℤ)-1 = P.sigma a i + (P.s : ℤ)*a i := by
    rw [sigma,eta_eq h,Nat.cast_add,Nat.cast_one]
    ring
  rw [delta, Nat.add_sub_cancel, he, Int.add_mul_ediv_left _ _ hs]
  omega

def machine (P : Shape) : DFA (Fin P.s) P.State where
  start := P.seed 0
  step := P.step
  accept := ∅

theorem machine_eval (h : P.form.Run a) (ds : List (Fin P.s)) :
    P.machine.eval ds = P.state a (readDigits ds) := by
  induction ds using List.reverseRecOn with
  | nil => exact seed_eq h (Nat.zero_le _)
  | append_singleton ds r ih =>
    rw [DFA.eval_append_singleton,ih,readDigits_append]
    exact step_eq h _ _

def output (P : Shape) (v : P.State) : ℤ :=
  P.sample v.2 (-1) / (P.s : ℤ)

theorem output_eq (h : P.form.Run a) (n : ℕ) :
    P.output (P.state a n) = P.delta a n := by
  have hl : 0 < P.left := by unfold left; omega
  rw [output,state_sample h n (by omega)]
  cases n with
  | zero =>
    have := eta_before h (n := 0) (by have := P.cap_pos; unfold cap at *; omega)
    simp [delta,sigma,this]
  | succ n =>
    rw [delta,show (↑(n+1) + (-1) : ℤ).toNat = n by omega]

theorem delta_automatic (h : P.form.Run a) : AutomaticOutput P.s (P.delta a) := by
  refine ⟨P.hs,P.State,P.state_finite,P.machine,P.output,fun ds => ?_⟩
  rw [machine_eval h,output_eq h]

/-- At zero the output is extended by zero; at n+1 it is Lambda(n+1). -/
def bias (P : Shape) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => P.deviation a n

def biasOutput (P : Shape) (v : P.State) : ℤ :=
  if v.1.val = 0 then 0 else
    (((P.s : ℤ)+1)*P.moment - P.s -
      ∑ i ∈ range P.s, P.sample v.2 (↑(i*P.d)-1)) / (P.s : ℤ)

theorem biasOutput_eq (h : P.form.Run a) (n : ℕ) :
    P.biasOutput (P.state a n) = P.bias a n := by
  have hl : 0 < P.left := by unfold left; omega
  cases n with
  | zero => simp [biasOutput,state,bias]
  | succ n =>
    have hn : (P.state a (n+1)).1.val ≠ 0 := by
      change min (n+1) P.left ≠ 0
      omega
    rw [biasOutput,ite_eq_right hn,bias]
    have he : (∑ i ∈ range P.s, P.sample (P.state a (n+1)).2 (↑(i*P.d)-1)) =
        ∑ i ∈ range P.s, P.sigma a (n+i*P.d) := by
      apply sum_congr rfl
      intro i hi
      have h1 : i*P.d ≤ P.w := Nat.mul_le_mul_right _ (mem_range.mp hi).le
      rw [state_sample h _ (by omega)]
      congr 1
      omega
    rw [he]
    have hr := rank_sigma h n
    have hd : P.deviation a n = P.rank a n - (P.s : ℤ)*((n : ℤ)+1) := by
      rw [deviation,rank]; ring
    have hs : (P.s : ℤ) ≠ 0 := by have := P.hs; omega
    suffices hm : ((P.s : ℤ)+1)*P.moment - P.s -
          (∑ i ∈ range P.s, P.sigma a (n+i*P.d)) = P.deviation a n * (P.s : ℤ) by
      rw [hm,Int.mul_ediv_cancel _ hs]
    rw [hd]
    linarith

theorem bias_automatic (h : P.form.Run a) : AutomaticOutput P.s (P.bias a) := by
  refine ⟨P.hs,P.State,P.state_finite,P.machine,P.biasOutput,fun ds => ?_⟩
  rw [machine_eval h,biasOutput_eq h]

def digits (P : Shape) (n : ℕ) : List (Fin P.s) :=
  ((P.s.digits n).attach.map (fun d => ⟨d.val, Nat.digits_lt_base P.hs d.property⟩)).reverse

theorem read_digits (P : Shape) (n : ℕ) : readDigits (P.digits n) = n := by
  simp [digits,readDigits,List.map_map,Function.comp_def,Nat.ofDigits_digits]

def evalDelta (P : Shape) (n : ℕ) : ℤ :=
  P.output (P.machine.eval (P.digits n))

def evalBias (P : Shape) (n : ℕ) : ℤ :=
  P.biasOutput (P.machine.eval (P.digits n))

def evalTerm (P : Shape) (n : ℕ) : ℤ :=
  if n = 0 then 0 else (((P.s : ℤ)+1)*n-1) / (P.s : ℤ) - P.evalDelta n

theorem evalDelta_eq (h : P.form.Run a) (n : ℕ) : P.evalDelta n = P.delta a n := by
  rw [evalDelta,machine_eval h,read_digits,output_eq h]

theorem evalBias_eq (h : P.form.Run a) (n : ℕ) : P.evalBias n = P.bias a n := by
  rw [evalBias,machine_eval h,read_digits,biasOutput_eq h]

theorem evalTerm_eq (h : P.form.Run a) {n : ℕ} (hn : 1 ≤ n) :
    P.evalTerm n = a (n-1) := by
  rw [evalTerm,ite_eq_right (by omega : n ≠ 0),evalDelta_eq h,delta_formula h hn]

end Greedy.AP.Shape