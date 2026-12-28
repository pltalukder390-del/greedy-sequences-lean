module

public import Conjectures.Dyadic.Stage

/-!
# The complete gap word

In chain r q there are r stages left before the final run of twos.
Their mesh sizes begin at 2^(r+1), and q doubles as the mesh halves.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Dyadic

def mesh (r : ℕ) := 2^(r+1)

theorem mesh_succ (r : ℕ) : mesh (r+1) = 2*mesh r := by
  unfold mesh
  rw [pow_succ, mul_comm]

theorem mesh_lb (r : ℕ) : 2 ≤ mesh r := by
  induction r with
  | zero => decide
  | succ r ih => rw [mesh_succ]; omega

def chain : ℕ → ℕ → Word
  | 0, q => rep [2] (q-1)
  | r+1, q => rep (row (mesh (r+1)) q) (mesh r) ++ chain r (2*q)

/-- The word G_e, for e ≥ 2. -/
def G (e : ℕ) := chain (e-1) 1

theorem chain_pos {r q : ℕ} {g : ℤ} (hg : g ∈ chain r q) : 0 < g := by
  induction r generalizing q with
  | zero =>
    rw [chain] at hg
    have h : g = 2 := by simpa using mem_rep hg
    omega
  | succ r ih =>
    rw [chain, List.mem_append] at hg
    exact hg.elim (fun h => row_pos (mesh_lb _) (mem_rep h)) ih

private theorem next_prod {P : ℤ} {q r : ℕ} (hp : (mesh (r+1) : ℤ)*q = P+1) :
    (mesh r : ℤ) * ((2*q : ℕ) : ℤ) = P+1 := by
  rw [mesh_succ, Nat.cast_mul, Nat.cast_ofNat] at hp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem chain_balance {P : ℤ} {q r : ℕ} (hq : 1 ≤ q)
    (hp : (mesh r : ℤ)*q = P+1) :
    Balance P (chain r q) (tiles (mesh r) (2*P-1) (notches (mesh r) q)) (carry P) := by
  induction r generalizing q with
  | zero =>
    change (2:ℤ)*q = P+1 at hp
    exact finish hq hp
  | succ r ih =>
    have ht := ih (show 1 ≤ 2*q by omega) (next_prod hp)
    rw [Nat.cast_mul, Nat.cast_ofNat] at ht
    rw [chain, mesh_succ, Nat.cast_mul, Nat.cast_ofNat]
    rw [mesh_succ, Nat.cast_mul, Nat.cast_ofNat] at hp
    exact (stage (by have := mesh_lb r; omega) hq hp).append ht

theorem chain_sum {P : ℤ} {q r : ℕ} (hq : 1 ≤ q)
    (hp : (mesh r : ℤ)*q = P+1) :
    (chain r q).sum = ((mesh r : ℤ)-2)*(2*P-1)+(P-1) := by
  induction r generalizing q with
  | zero =>
    change (2:ℤ)*q = P+1 at hp
    rw [chain, sum_rep, Nat.cast_sub hq]
    simp only [show mesh 0 = 2 by decide, Nat.cast_ofNat, Nat.cast_one, List.sum_cons,
      List.sum_nil]
    linarith
  | succ r ih =>
    rw [chain, List.sum_append, sum_rep, row_sum (mesh_lb _) hq hp,
      ih (by omega) (next_prod hp), mesh_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring

theorem chain_len {P : ℤ} {q r : ℕ} (hq : 1 ≤ q)
    (hp : (mesh r : ℤ)*q = P+1) :
    2*((chain r q).length : ℤ) =
      2*((mesh r : ℤ)-2)*(P-1) + (r : ℤ)*(P+1) + (P-1) := by
  induction r generalizing q with
  | zero =>
    change (2:ℤ)*q = P+1 at hp
    simp [chain, show mesh 0 = 2 by decide, Nat.cast_sub hq]
    linarith
  | succ r ih =>
    have ih' := ih (by omega : 1 ≤ 2*q) (next_prod hp)
    rw [chain, List.length_append, len_rep, Nat.cast_add, Nat.cast_mul,
      row_len (mesh_lb _) hq hp, mesh_succ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
    rw [mesh_succ, Nat.cast_mul, Nat.cast_ofNat] at hp
    linarith

theorem initial_prod {e : ℕ} (he : 2 ≤ e) :
    (mesh (e-1) : ℤ) * (↑(1:ℕ) : ℤ) = ((2:ℤ)^e-1)+1 := by
  simp [mesh, Nat.sub_add_cancel (show 1 ≤ e by omega)]

/-- Span in the value coordinate. -/
theorem G_sum {e : ℕ} (he : 2 ≤ e) :
    (G e).sum = 2*((2:ℤ)^e-2)*(2^e-1) := by
  have hp := initial_prod he
  rw [G, chain_sum (by decide) hp]
  simp only [Nat.cast_one, mul_one, sub_add_cancel] at hp
  rw [hp]
  ring

/-- Length in the index coordinate. -/
theorem G_length {e : ℕ} (he : 2 ≤ e) :
    ((G e).length : ℤ) = ((2:ℤ)^e-2)*(2^e-1) + ((e : ℤ)-2)*2^(e-1) + 1 := by
  have hp := initial_prod he
  have h := chain_len (by decide) hp
  simp only [Nat.cast_one, mul_one, sub_add_cancel] at hp
  rw [hp, Nat.cast_sub (by omega : 1 ≤ e), Nat.cast_one] at h
  have heq : (2:ℤ)^e = 2^(e-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
  unfold G
  rw [heq] at h ⊢
  linarith

theorem P_lb {e : ℕ} (he : 2 ≤ e) : 3 ≤ (2:ℤ)^e-1 := by
  have : (2:ℤ)^2 ≤ 2^e := pow_le_pow_right₀ (by decide) he
  omega

theorem G_nonempty {e : ℕ} (he : 2 ≤ e) : 0 < (G e).length := by
  have hpos : 0 < (G e).sum := by
    have := P_lb he
    rw [G_sum he]
    exact mul_pos (mul_pos (by decide) (by omega)) (by omega)
  by_contra! h
  have hnil := List.length_eq_zero_iff.mp (show (G e).length = 0 by omega)
  simp [hnil] at hpos

theorem first_period {e : ℕ} (he : 2 ≤ e) :
    Balance (2^e-1) (G e) (fun _ => False) (carry (2^e-1)) := by
  have h := chain_balance (by decide) (initial_prod he)
  intro x
  have hn : ¬ tiles (mesh (e-1)) (2*((2:ℤ)^e-1)-1)
        (notches (mesh (e-1)) (↑(1:ℕ))) x := by
    rintro ⟨_,_,_,hi⟩
    rw [notches_iff] at hi
    obtain ⟨l,_,_,_⟩ := hi
    omega
  simpa only [G, hn, false_or] using h x

/-- All pending points at the seam are already holes in the next first row. -/
theorem seam {e : ℕ} (he : 2 ≤ e) {x : ℤ} (hx : carry (2^e-1) x) :
    Skip (G e) x := by
  obtain ⟨r, rfl⟩ : ∃ r, e = r+2 := ⟨e-2,by omega⟩
  have hp := initial_prod he
  rw [show r+2-1 = r+1 by omega] at hp
  obtain ⟨n, hn⟩ : ∃ n, mesh r = n+1 := ⟨mesh r - 1, by have := mesh_lb r; omega⟩
  rw [G, show r+2-1 = r+1 by omega, chain, hn, rep, Skip, mark_append, mark_append]
  left
  left
  rw [← Skip, skip_row (mesh_lb _) (by decide) hp]
  obtain ⟨l, hl, hl', h⟩ := hx
  simp only [Nat.cast_one, mul_one, sub_add_cancel] at hp
  have heven : (2:ℤ)^(r+2) = 2^(r+1)*2 := by rw [pow_succ]
  exact .inr ⟨0,by decide,by decide,by rw [zero_mul]; omega,by rw [zero_mul]; omega⟩

/-- Repetition from a completely empty initial forbidden set. -/
theorem periods {e : ℕ} (he : 2 ≤ e) (n : ℕ) :
    Balance (2^e-1) (rep (G e) (n+1)) (fun _ => False) (carry (2^e-1)) := by
  let P := (2:ℤ)^e-1
  have h0 := first_period he
  have h1 : Balance P (G e) (carry P) (carry P) := by
    intro x
    have hx := h0 x
    rw [false_or] at hx
    rw [hx]
    exact or_iff_right_of_imp (fun hh => .inl (seam he hh))
  have hr (k : ℕ) : Balance P (rep (G e) k) (carry P) (carry P) := by
    induction k with
    | zero => intro x; simp [rep, Hit, Skip, Mark]
    | succ k ih => rw [rep]; exact h1.append ih
  rw [rep]
  exact h0.append (hr n)

theorem inside {e : ℕ} (he : 2 ≤ e) (n : ℕ) {x : ℤ}
    (hx : x ≤ (rep (G e) (n+1)).sum) :
    Hit (2^e-1) (rep (G e) (n+1)) x ↔ Skip (rep (G e) (n+1)) x := by
  have h := periods he n x
  have hno : ¬carry (2^e-1) (x-(rep (G e) (n+1)).sum) := by
    rintro ⟨l,hl,_,hl'⟩
    have := P_lb he
    omega
  simpa only [false_or, hno, or_false] using h

end Greedy.Dyadic
