module

public import Conjectures.Hidden.State

/-!
# A local certificate for the five-term expression

For z = 5x+30+r, the only possible first terms of a representation
are x,x+1,x+2,x+3. From a proposed starting point read the next six
terms with gaps one or two. The computation reads at most position 15.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Hidden

def walk (v : ℕ → State) (y : ℕ) : ℕ → ℕ
  | 0 => y
  | n+1 =>
    let u := walk v y n
    if lit (v (u+1)) then u+1 else u+2

def imageAt (v : ℕ → State) (y : ℕ) : ℕ :=
  y + walk v y 2 + walk v y 3 + walk v y 4 + walk v y 6

def hit (v : ℕ → State) (z : ℕ) : Bool :=
  (List.range 4).any fun y => lit (v y) && (imageAt v y == z)

def valid (v : ℕ → State) : Bool :=
  (List.range 5).all fun r => (!lit (go (v 6) r)) == hit v (30+r)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem checked : ∀ w ∈ words, ∀ r : Fin 5, valid (child w r.val) = true := by
  have test : words.all (fun w => (List.range 5).all (fun r => valid (child w r))) = true := by
    decide +kernel
  intro w hw r
  exact List.all_eq_true.mp (List.all_eq_true.mp test w hw) r.val
    (List.mem_range.mpr r.isLt)

theorem walk_le (v : ℕ → State) (y n : ℕ) : walk v y n ≤ y+2*n := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [walk]; dsimp only; split <;> omega

theorem hit_eq {v w : ℕ → State} (same : ∀ j ≤ 15, v j = w j) (z : ℕ) :
    hit v z = hit w z := by
  have local_walk (y : ℕ) (hy : y < 4) (n : ℕ) (hn : n ≤ 6) :
      walk v y n = walk w y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have := walk_le w y n
      rw [walk,walk,ih (by omega)]
      dsimp only
      rw [same _ (by omega)]
  have equiv (f : ℕ → State) (z : ℕ) :
      hit f z ↔ ∃ y < 4, lit (f y) ∧ imageAt f y = z := by
    simp [hit,List.any_eq_true]
  apply Bool.eq_iff_iff.mpr
  rw [equiv,equiv]
  apply exists_congr
  intro y
  by_cases hy : y < 4
  · simp only [imageAt,same y (by omega),local_walk y hy 2 (by decide),
      local_walk y hy 3 (by decide),local_walk y hy 4 (by decide),local_walk y hy 6 le_rfl]
  · simp [hy]

theorem late (x r : ℕ) (hr : r < 5) :
    (!lit (Q (5*x+30+r))) = hit (fun j => Q (x+j)) (30+r) := by
  let d : Fin 5 := ⟨x%5,by omega⟩
  let v := child (atPos (x/5)) d.val
  have same (j : ℕ) (hj : j ≤ 15) : v j = Q (x+j) := by
    unfold v
    rw [shift _ _ _ d.isLt hj, show 5*(x/5)+d.val = x by dsimp [d]; omega]
  have eq := List.all_eq_true.mp (checked _ (cover (x/5)) d) r (List.mem_range.mpr hr)
  change ((!lit (go (v 6) r)) == hit v (30+r)) = true at eq
  rw [same 6 (by decide),hit_eq (w := fun j => Q (x+j)) same] at eq
  rw [show 5*x+30+r = 5*(x+6)+r by omega,digit _ _ hr]
  exact beq_iff_eq.mp eq

def initial (j : ℕ) : State := child (0,1,1,2) 0 j

theorem initial_eq (j : ℕ) (hj : j ≤ 15) : initial j = Q j := by
  have eq : atPos 0 = (0,1,1,2) := by
    have aux (r : ℕ) (hr : r < 5) : Q r = go 0 r := by
      simpa only [Nat.mul_zero,Nat.zero_add,Q_zero] using digit 0 r hr
    change (Q 0,Q 1,Q 2,Q 3) = _
    rw [Q_zero,aux 1 (by decide),aux 2 (by decide),aux 3 (by decide)]
    decide
  unfold initial
  rw [← eq,shift _ _ _ (by decide) hj]
  simp

theorem small_eq (z : ℕ) (hz : z < 30) : Q z = go (initial (z/5)) (z%5) := by
  rw [initial_eq _ (by omega),← digit _ _ (by omega),Nat.div_add_mod]

theorem seed (z : ℕ) (hz : z < 20) : lit (Q z) = true ↔ 0 < z := by
  have test : (List.range 20).all (fun u =>
      lit (go (initial (u/5)) (u%5)) == decide (0 < u)) = true := by decide +kernel
  rw [small_eq z (by omega),beq_iff_eq.mp (List.all_eq_true.mp test z (List.mem_range.mpr hz))]
  simp

theorem early (z : ℕ) (lo : 20 ≤ z) (hi : z < 30) : (!lit (Q z)) = hit Q z := by
  have test : (List.range 30).all (fun u =>
      decide (u < 20) || ((!lit (go (initial (u/5)) (u%5))) == hit initial u)) = true := by
    decide +kernel
  have he := List.all_eq_true.mp test z (List.mem_range.mpr hi)
  rw [small_eq z hi,← hit_eq initial_eq]
  simpa only [decide_eq_false (by omega : ¬ z < 20),Bool.false_or,beq_iff_eq] using he

theorem local_rule (z : ℕ) (hz : 20 ≤ z) :
    let x := (z-30)/5
    (!lit (Q z)) = hit (fun j => Q (x+j)) (z-5*x) := by
  dsimp only
  by_cases he : z < 30
  · simpa [show (z-30)/5 = 0 by omega] using early z hz he
  have eq := late ((z-30)/5) ((z-30)%5) (by omega)
  rw [show 5*((z-30)/5)+30+(z-30)%5 = z by omega,
    show 30+(z-30)%5 = z-5*((z-30)/5) by omega] at eq
  exact eq

end Greedy.Hidden
