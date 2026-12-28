module

public import Conjectures.Greedy.Blocks

/-!
# An 89-state binary machine for (1,-2,2,1)

Number states and digits from zero. Byte 2s+r of the integer 'edges'
is the successor for digit r, with the low byte first. Bit s of 'outputs'
gives membership. The list of triples is only a proposed invariant.
The closure proof below and the local rule check do not rely on the
method which produced these data.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

abbrev State := Fin 89

def edges : ℕ := 0x15530b580706570d5655213e21353c54530741521631514211502b4c2d2c38374f2c124e4d362544094c131e1d1c4b090807212e34134a49481b474625043f354544434241402d352d203f352d3e283d3c0d11332d352d2e323b3a0d0d1139342e2d2c383736130a0921352d2e3411333207060531302f2e2d2c2b08072a2925282726252423220921201f161817161514131e1d1c1b1a19161817161514131211100f0e0d0c0b0a09080706050403020100
def outputs : ℕ := 0x1bffbb9d5df667bfbb7b57e

def go (s : State) (r : ℕ) : State :=
  ⟨((edges >>> (16*s.val+8*r)) % 256) % 89, Nat.mod_lt _ (by decide)⟩

def lit (s : State) : Bool := (outputs >>> s.val) % 2 == 1

def machine : DFA (Fin 2) State where
  start := 0
  step s r := go s r.val
  accept := {s | lit s}

def Q (n : ℕ) : State :=
  if h : n = 0 then 0 else go (Q (n/2)) (n%2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem Q_zero : Q 0 = 0 := by rw [Q]; simp

theorem digit (n r : ℕ) (hr : r < 2) :
    Q (2*n+r) = go (Q n) r := by
  rw [Q]
  split
  · rw [show n = 0 by omega,show r = 0 by omega,Q_zero]
    decide
  rw [show (2*n+r)/2 = n by omega,show (2*n+r)%2 = r by omega]

theorem eval (ds : List (Fin 2)) : machine.eval ds = Q (readDigits ds) := by
  induction ds using List.reverseRecOn with
  | nil => exact Q_zero.symm
  | append_singleton ds r ih =>
    rw [DFA.eval_append_singleton,ih,readDigits_append,digit _ _ r.isLt]
    rfl

abbrev Triple := State × State × State

def words : List Triple :=
  [(0,1,2), (1,2,3), (2,3,4), (3,4,5), (4,5,6), (4,37,70),
   (5,6,7), (6,7,8), (6,7,50), (6,7,83), (7,8,9), (7,8,43),
   (7,50,46), (7,50,51), (7,83,21), (8,9,10), (8,9,75), (8,43,44),
   (9,10,11), (9,10,19), (9,34,35), (9,68,37), (9,75,28), (10,11,12),
   (10,19,52), (10,19,54), (11,12,13), (12,13,14), (13,14,15), (13,58,59),
   (13,60,61), (13,87,6), (14,15,16), (14,15,62), (15,16,17), (15,62,33),
   (15,62,45), (16,17,13), (16,17,18), (17,13,14), (17,13,58), (17,13,60),
   (17,13,87), (17,18,19), (18,19,20), (18,19,52), (18,19,76), (19,20,21),
   (19,52,46), (19,52,51), (19,52,57), (19,54,55), (19,54,77), (19,76,9),
   (19,76,43), (20,21,22), (21,22,23), (21,22,25), (21,22,31), (22,23,24),
   (22,25,26), (22,31,32), (22,31,64), (22,31,80), (23,24,22), (24,22,25),
   (24,22,31), (25,26,4), (25,26,27), (25,26,88), (26,4,37), (26,27,28),
   (26,27,72), (26,88,11), (27,28,29), (27,72,73), (28,29,30), (28,29,84),
   (29,30,19), (29,84,60), (30,19,20), (30,19,52), (30,19,76), (31,32,33),
   (31,32,45), (31,64,65), (31,80,17), (32,33,9), (32,45,53), (33,9,10),
   (33,9,34), (33,9,75), (34,35,36), (35,36,5), (35,36,37), (36,5,6),
   (36,37,38), (36,37,41), (37,38,39), (37,41,42), (37,70,71), (38,39,40),
   (39,40,35), (40,35,36), (41,42,7), (42,7,8), (42,7,83), (43,44,45),
   (43,44,79), (44,45,46), (44,79,55), (45,46,33), (45,46,45), (45,46,47),
   (45,51,17), (45,53,33), (45,53,45), (45,53,63), (46,33,9), (46,45,53),
   (46,47,48), (46,47,85), (47,48,49), (47,85,86), (48,49,22), (49,22,23),
   (49,22,31), (50,46,45), (50,51,17), (50,82,65), (51,17,13), (51,17,18),
   (52,46,45), (52,51,17), (52,57,17), (53,33,9), (53,45,46), (53,45,51),
   (53,63,21), (54,55,56), (54,77,78), (55,56,44), (56,44,45), (57,17,13),
   (58,59,50), (59,50,46), (59,50,82), (60,61,40), (61,40,35), (62,33,9),
   (62,45,53), (63,21,22), (64,65,66), (65,66,67), (65,66,81), (66,67,68),
   (66,81,49), (67,68,69), (68,37,70), (68,69,59), (69,59,50), (70,71,62),
   (71,62,45), (72,73,74), (73,74,45), (74,45,46), (75,28,29), (76,9,10),
   (76,9,68), (76,43,44), (77,78,18), (78,18,19), (79,55,56), (80,17,13),
   (80,17,18), (81,49,22), (82,65,66), (83,21,22), (84,60,61), (85,86,27),
   (86,27,72), (87,6,7), (88,11,12)]

def pick (w : Triple) (j : ℕ) : State :=
  if j = 0 then w.1 else if j = 1 then w.2.1 else w.2.2

def atPos (n : ℕ) : Triple := (Q n,Q (n+1),Q (n+2))

def children (w : Triple) (r : ℕ) : Triple :=
  if r = 0 then (go w.1 0,go w.1 1,go w.2.1 0)
  else (go w.1 1,go w.2.1 0,go w.2.1 1)

theorem children_eq (n r : ℕ) (hr : r < 2) :
    atPos (2*n+r) = children (atPos n) r := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · change (Q (2*n+0),Q (2*n+1),Q (2*n+2)) = (go (Q n) 0,go (Q n) 1,go (Q (n+1)) 0)
    rw [digit n 0 (by decide),digit n 1 (by decide),show 2*n+2=2*(n+1)+0 by omega,
      digit _ 0 (by decide)]
  · change (Q (2*n+1),Q (2*n+1+1),Q (2*n+1+2)) = (go (Q n) 1,go (Q (n+1)) 0,go (Q (n+1)) 1)
    rw [digit n 1 (by decide),show 2*n+1+1=2*(n+1)+0 by omega,
      show 2*n+1+2=2*(n+1)+1 by omega,digit _ 0 (by decide),digit _ 1 (by decide)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem closed : ∀ w ∈ words, ∀ r : Fin 2, children w r.val ∈ words := by
  have test : words.all (fun w => (List.range 2).all fun r =>
      words.contains (children w r)) = true := by decide +kernel
  intro w hw r
  have he := List.all_eq_true.mp (List.all_eq_true.mp test w hw) r.val (List.mem_range.mpr r.isLt)
  simpa using he

theorem first : atPos 0 = (0,1,2) := by
  have one := digit 0 1 (by decide)
  have two := digit 1 0 (by decide)
  change Q 1 = _ at one
  change Q 2 = _ at two
  change (Q 0,Q 1,Q 2) = _
  rw [two,one,Q_zero]
  decide

theorem cover (n : ℕ) : atPos n ∈ words := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn,first]
      exact List.mem_cons_self
    let r : Fin 2 := ⟨n%2,by omega⟩
    have he := closed _ (ih (n/2) (by omega)) r
    rw [← children_eq _ _ r.isLt,show 2*(n/2)+r.val = n by dsimp [r]; omega] at he
    exact he

def oct (s : State) (j : ℕ) : State :=
  go (go (go s (j/4)) (j/2%2)) (j%2)

theorem oct_eq (n j : ℕ) (hj : j < 8) : oct (Q n) j = Q (8*n+j) := by
  unfold oct
  rw [← digit _ _ (by omega),← digit _ _ (by omega),← digit _ _ (by omega)]
  congr 1
  omega

def view (w : Triple) (j : ℕ) : State := oct (pick w (j/8)) (j%8)

theorem view_eq (n j : ℕ) (hj : j < 24) : view (atPos n) j = Q (8*n+j) := by
  have hh (i : ℕ) (hi : i < 3) : pick (atPos n) i = Q (n+i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> rfl
  unfold view
  rw [hh _ (by omega),oct_eq _ _ (by omega)]
  congr 1
  omega

end Greedy.Index
