module

public import Conjectures.Hidden.Recognition

/-!
# A certificate for bounded discrepancy

The three weight vectors are w, Mw, M²w; M³w = Mw. For each there
is an interval attached to each state. Reading a digit sends the
corresponding interval into the interval for the new state.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Hidden

abbrev Level := Fin 3

def up (k : Level) : Level := if k = 1 then 2 else 1

def entry (xs : List ℤ) (m : State) : ℤ := xs[m.val]?.getD 0

def weight (k : Level) (m : State) : ℤ :=
  if k = 0 then (if lit m then 1 else -5)
  else if k = 1 then entry [-1,5,5,-1,-1,-1,-1,-1,-1,5,-1,-1,5,-1,5] m
  else entry [13,-5,-5,1,1,1,1,1,-5,1,1,1,1,1,1] m

def lo (k : Level) (m : State) : ℤ :=
  if k = 0 then entry [0,-5,-3,-2,-2,-1,-1,0,1,-3,-1,-4,-3,-3,-2] m
  else if k = 1 then entry [0,-1,9,2,1,1,0,-1,-2,-3,1,-3,-4,-3,-4] m
  else entry [0,8,3,-2,-2,-1,-1,0,1,-3,-1,-4,-3,-3,-2] m

def hi (k : Level) (m : State) : ℤ :=
  if k = 0 then entry [0,-4,-3,10,11,11,12,13,14,9,11,9,10,9,10] m
  else if k = 1 then entry [0,4,9,14,14,13,13,12,11,9,13,10,9,9,8] m
  else entry [0,13,3,10,11,11,12,13,14,9,11,9,10,9,10] m

def prefixSum (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => prefixSum v n + v n

def partialSum (k : Level) (m : State) (r : ℕ) : ℤ :=
  prefixSum (fun j => weight k (go m j)) r

def total (k : Level) (n : ℕ) : ℤ := prefixSum (fun j => weight k (Q j)) n

set_option maxRecDepth 3000 in
theorem next_weight : ∀ k m, partialSum k m 5 = weight (up k) m := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem enclosure :
    ∀ (k : Level) (m : State) (r : Fin 5),
      lo k (go m r.val) ≤ lo (up k) m + partialSum k m r.val ∧
      hi (up k) m + partialSum k m r.val ≤ hi k (go m r.val) := by
  have he : (List.finRange 3).all (fun k => (List.finRange 15).all (fun m =>
      (List.finRange 5).all fun r =>
        decide (lo k (go m r.val) ≤ lo (up k) m + partialSum k m r.val) &&
        decide (hi (up k) m + partialSum k m r.val ≤ hi k (go m r.val)))) = true := by
    decide +kernel
  intro k m r
  have hk := List.all_eq_true.mp he k (by simp)
  have hm := List.all_eq_true.mp hk m (by simp)
  simpa using List.all_eq_true.mp hm r (by simp)

theorem subtotal (k : Level) (n r : ℕ) (hr : r ≤ 5) :
    total k (5*n+r) = total k (5*n) + partialSum k (Q n) r := by
  induction r with
  | zero => simp [partialSum,prefixSum]
  | succ r ih =>
    have hh := ih (by omega)
    unfold total partialSum at *
    rw [← Nat.add_assoc,prefixSum,prefixSum,digit _ _ hr,hh,add_assoc]

theorem scale (k : Level) (n : ℕ) : total k (5*n) = total (up k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,subtotal _ _ _ le_rfl,next_weight,ih]
    rfl

theorem bound (n : ℕ) (k : Level) :
    lo k (Q n) ≤ total k n ∧ total k n ≤ hi k (Q n) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn,Q_zero]
      exact (by decide : ∀ k : Level, lo k 0 ≤ total k 0 ∧ total k 0 ≤ hi k 0) k
    let r : Fin 5 := ⟨n%5,by omega⟩
    obtain ⟨il,iu⟩ := ih (n/5) (by omega) (up k)
    obtain ⟨cl,cu⟩ := enclosure k (Q (n/5)) r
    have eq := subtotal k (n/5) r.val r.isLt.le
    rw [scale,show 5*(n/5)+r.val = n by dsimp [r]; omega] at eq
    have q := digit (n/5) _ r.isLt
    rw [show 5*(n/5)+r.val = n by dsimp [r]; omega] at q
    rw [q,eq]
    omega

theorem error_bound (n : ℕ) : -5 ≤ total 0 n ∧ total 0 n ≤ 14 := by
  have := bound n 0
  have := (by decide : ∀ m, -5 ≤ lo 0 m ∧ hi 0 m ≤ 14) (Q n)
  omega

theorem step (n : ℕ) :
    total 0 (n+1) = total 0 n + if lit (Q n) then 1 else -5 := rfl

variable {a : ℕ → ℤ}

theorem actual_total (h : form.Run a) (i : ℕ) :
    total 0 ((a i).toNat+1) = 6*((i:ℤ)+1) - 5*(a i+1) := by
  have one (j : ℕ) : lit (Q (a j).toNat) = true :=
    (correct h _).mpr ⟨j, (Int.toNat_of_nonneg (h.pos j).le).symm⟩
  induction i with
  | zero =>
    have e := h.init 0 (show 0 < 6 by decide)
    rw [step,ite_eq_left (one 0),e]
    have := (seed 0 (by decide)).not.mpr (by decide)
    rw [Nat.cast_zero,show ((0:ℤ)+1).toNat = 0+1 by decide,step,ite_eq_right this]
    change (0:ℤ) + -5 + 1 = _
    norm_num
  | succ i ih =>
    have hp := h.pos i
    have := h.inc (show i < i+1 by omega)
    have := gap h i
    rw [step,ite_eq_left (one _)]
    by_cases small : a (i+1) = a i+1
    · rw [show (a (i+1)).toNat = (a i).toNat+1 by omega,ih]
      omega
    have hole : lit (Q ((a i).toNat+1)) ≠ true := by
      rw [Ne,correct h,show (↑((a i).toNat+1):ℤ) = a i+1 by omega,one_step h]
      exact small
    rw [show (a (i+1)).toNat = (a i).toNat+1+1 by omega,step,ite_eq_right hole,ih]
    omega

theorem bounded (h : form.Run a) (i : ℕ) :
    0 ≤ 6*((i:ℤ)+1)-5*a i ∧ 6*((i:ℤ)+1)-5*a i ≤ 19 := by
  have := error_bound ((a i).toNat+1)
  rw [actual_total h i] at this
  omega

end Greedy.Hidden
