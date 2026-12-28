module

public import Conjectures.Index.Check

/-!
# A marked start of a long interval of period four

At odd scales k >= 5 put 3x = 176*2^k - 16. The position x is a
multiple of four but is selected. Immediately after it the ordinary
rule "all nonmultiples of four" holds until at least 60*2^k.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Index

def phase (n : ℕ) : State :=
  if n%4 = 0 then 53 else if n%4 = 2 then 46 else 45

theorem phase_bit (n : ℕ) : lit (phase n) = true ↔ n%4 ≠ 0 := by
  unfold phase
  split_ifs <;> simp_all [show lit 53 = false by decide,show lit 46 = true by decide,
    show lit 45 = true by decide]

theorem phase_next (n r : ℕ) (hr : r < 2) : go (phase n) r = phase (2*n+r) := by
  have test : ∀ u < 4, ∀ v < 2, go (phase u) v = phase (2*u+v) := by decide
  have h := test (n%4) (by omega) r hr
  have e : (2*(n%4)+r)%4 = (2*n+r)%4 := by omega
  simpa only [phase,Nat.mod_mod,e] using h

def four (s : State) (r : ℕ) : State := go (go s (r/2)) (r%2)

theorem four_eq (n r : ℕ) (hr : r < 4) : Q (4*n+r) = four (Q n) r := by
  unfold four
  rw [← digit _ _ (by omega),← digit _ _ (by omega)]
  congr 1
  omega

theorem phase_four (n r : ℕ) (hr : r < 4) : four (phase n) r = phase (4*n+r) := by
  unfold four
  rw [phase_next _ _ (by omega),phase_next _ _ (by omega)]
  congr 1
  omega

def edge (b : Bool) (i : ℕ) : State :=
  if b then [35,36,5,6,7,50,46,45][i]?.getD 0
  else [27,28,29,30,19,52,46,45][i]?.getD 0

theorem edge_step : ∀ b, ∀ j < 8,
    four (edge b (4+j/4)) (j%4) = edge (!b) j := by
  decide +kernel

structure Tile (x u : ℕ) : Prop where
  mult : x%4 = 0
  room : x+6 ≤ u
  head : ∃ b : Bool, ∀ j < 6, Q (x+j) = edge b j
  tail : ∀ n, x+6 ≤ n → n < u → Q n = phase n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem start_tile : Tile 1872 1920 := by
  have front : ∀ j < 6, Q (1872+j) = edge true j := by decide +kernel
  have back : ∀ i < 42, Q (1878+i) = phase (1878+i) := by decide +kernel
  refine ⟨by decide,by decide,⟨true,front⟩,fun n h1 h2 => ?_⟩
  obtain ⟨i,hi,rfl⟩ : ∃ i < 42, n = 1878+i := ⟨n-1878,by omega,by omega⟩
  exact back i hi

theorem Tile.next {x u : ℕ} (t : Tile x u) : Tile (4*x+16) (4*u) := by
  obtain ⟨b,hb⟩ := t.head
  have left (j : ℕ) (hj : j < 8) : Q (4*x+16+j) = edge (!b) j := by
    rw [show 4*x+16+j = 4*(x+(4+j/4))+j%4 by omega,
      four_eq _ _ (by omega),hb _ (by omega),edge_step b j hj]
  have room := t.room
  refine ⟨by omega,by omega,⟨!b,fun j hj => left j (by omega)⟩,fun n hn hu => ?_⟩
  by_cases h : n < 4*(x+6)
  · obtain ⟨j,hj,rfl⟩ : ∃ j : ℕ, (j=6 ∨ j=7) ∧ n=4*x+16+j :=
      ⟨n-(4*x+16),by omega,by omega⟩
    rw [left j (by omega)]
    rcases hj with rfl|rfl
    · rw [show phase (4*x+16+6) = 46 by simp [phase,show (4*x+16+6)%4=2 by omega]]
      cases b <;> decide
    · rw [show phase (4*x+16+7) = 45 by simp [phase,show (4*x+16+7)%4=3 by omega]]
      cases b <;> decide
  have hn4 : 4*(n/4)+n%4 = n := by omega
  calc
    Q n = Q (4*(n/4)+n%4) := congrArg Q hn4.symm
    _ = four (Q (n/4)) (n%4) := four_eq _ _ (by omega)
    _ = four (phase (n/4)) (n%4) := by rw [t.tail _ (by omega) (by omega)]
    _ = phase (4*(n/4)+n%4) := phase_four _ _ (by omega)
    _ = phase n := congrArg phase hn4

theorem Tile.bits {x u : ℕ} (t : Tile x u) :
    bit x = true ∧ ∀ n, x < n → n < u → (bit n = true ↔ n%4 ≠ 0) := by
  obtain ⟨b,hb⟩ := t.head
  have hs : ∀ c, ∀ j < 6, lit (edge c j) = true ↔ j=0 ∨ j%4 ≠ 0 := by decide +kernel
  constructor
  · unfold bit
    rw [show Q x = edge b 0 from hb 0 (by decide)]
    exact (hs b 0 (by decide)).mpr (.inl rfl)
  intro n hn hu
  unfold bit
  by_cases large : x+6 ≤ n
  · rw [t.tail n large hu,phase_bit]
  obtain ⟨j,hj,rfl⟩ : ∃ j < 6, n=x+j := ⟨n-x,by omega,by omega⟩
  rw [hb j hj,hs b j hj]
  have := t.mult
  omega

theorem tiles (k : ℕ) : ∃ x, 3*x+16=176*2^(5+2*k) ∧ Tile x (60*2^(5+2*k)) := by
  induction k with
  | zero => exact ⟨1872,by decide,start_tile⟩
  | succ k ih =>
    obtain ⟨x,hx,t⟩ := ih
    refine ⟨4*x+16,?_⟩
    rw [show 5+2*(k+1)=5+2*k+2 by omega,pow_add]
    rw [show 60*(2^(5+2*k)*2^2) = 4*(60*2^(5+2*k)) by ring]
    exact ⟨by omega,t.next⟩

end Greedy.Index
