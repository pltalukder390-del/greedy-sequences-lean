module

public import Conjectures.Dyadic.Realize
public import Conjectures.Dyadic.Period

/-!
# Least period

The largest gap occurs exactly 2^(e-1) times per word, whereas the
length is odd. Counting over a common multiple of two proposed
periods then forces every period to be a multiple of the given one.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Dyadic

private theorem period_mod {f : ℕ → ℤ} {p : ℕ} (hp : 0 < p)
    (h : ∀ i, f (i+p) = f i) (i : ℕ) : f (i%p) = f i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < p
    · rw [Nat.mod_eq_of_lt hi]
    rw [Nat.mod_eq_sub_mod (by omega : p ≤ i), ih (i-p) (by omega)]
    simpa [Nat.sub_add_cancel (show p ≤ i by omega)] using (h (i-p)).symm

theorem primitive {w : Word} {g : ℤ} (hw : 0 < w.length)
    (hc : w.length.Coprime (w.count g)) {p : ℕ} (hp : 0 < p)
    (h : ∀ i, letter w (i+p) = letter w i) : w.length ∣ p := by
  let v : Word := List.ofFn (fun j : Fin p => letter w j.val)
  have hv : v.length = p := by simp [v]
  have he : rep w p = rep v w.length := by
    apply List.ext_getElem
    · simp [hv, mul_comm]
    intro i hi hi'
    rw [letter_rep hw hi, get_rep (show 0 < v.length by omega) hi']
    simp only [v, List.length_ofFn, List.getElem_ofFn]
    exact (period_mod hp h i).symm
  have hcnt := congrArg (List.count g) he
  rw [count_rep, count_rep] at hcnt
  exact hc.dvd_of_dvd_mul_right (Dvd.intro _ hcnt.symm)

private theorem row_le {g : ℤ} {h q : ℕ} (hh : 2 ≤ h) (hg : g ∈ row h q) :
    g ≤ (h : ℤ) := by
  have aux {w : Word} {b : ℤ} (hm : g ∈ comb w b q) : g ∈ w ∨ g = b := by
    rcases List.mem_append.mp hm with hr | hw
    · simpa using mem_rep hr
    · exact .inl hw
  rcases List.mem_append.mp hg with ha | hb
  · rcases aux ha with hw | rfl
    · have : g = 1 := by simpa using mem_rep hw
      omega
    · omega
  · have h' := aux hb
    rw [List.mem_singleton] at h'
    omega

private theorem chain_le {g : ℤ} {r q : ℕ} (hg : g ∈ chain r q) : g ≤ (mesh r : ℤ) := by
  induction r generalizing q with
  | zero =>
    rw [chain] at hg
    have : g = 2 := by simpa using mem_rep hg
    rw [this]
    decide
  | succ r ih =>
    rw [chain, List.mem_append] at hg
    rcases hg with ha | hb
    · exact row_le (mesh_lb _) (mem_rep ha)
    · have := ih hb
      rw [mesh_succ]
      omega

theorem G_count {e : ℕ} (he : 2 ≤ e) :
    (G e).count (2^e-1) = 2^(e-1) := by
  obtain ⟨r,rfl⟩ : ∃ r, e = r+2 := ⟨e-2, by omega⟩
  let P := (2:ℤ)^(r+2)-1
  have hp : (mesh (r+1) : ℤ) = P+1 := by simp [mesh, P]
  have hp' : 3 ≤ P := P_lb he
  have low : P ∉ chain r (2*1) := by
    intro hin
    have := chain_le hin
    rw [mesh_succ] at hp
    omega
  have lo : P ∉ ones (mesh (r+1)) := by
    intro hin
    have : P = 1 := by simpa using mem_rep hin
    omega
  have top : (row (mesh (r+1)) 1).count P = 1 := by
    have eq : row (mesh (r+1)) 1 = ones (mesh (r+1)) ++ [P] := by
      simp [row, comb, rep, hp]
    rw [eq, List.count_append, List.count_eq_zero.mpr lo]
    simp
  change (G (r+2)).count P = _
  rw [G, show r+2-1 = r+1 by omega, chain, List.count_append, count_rep, top,
    List.count_eq_zero.mpr low, mul_one, add_zero]
  rfl

theorem G_odd {e : ℕ} (he : 2 ≤ e) : (G e).length % 2 = 1 := by
  have h := G_length he
  have he1 : (2:ℤ)^e = 2*2^(e-1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
  have he2 : (2:ℤ)^(e-1) = 2*2^(e-2) := by
    rw [mul_comm, ← pow_succ, show e-2+1 = e-1 by omega]
  have heq : ((G e).length : ℤ) =
      2*((2^(e-1)-1)*(2^e-1) + ((e : ℤ)-2)*2^(e-2)) + 1 := by
    rw [h, he1, he2]
    ring
  omega

theorem G_minimal {e : ℕ} (he : 2 ≤ e) {p : ℕ} (hp : 0 < p)
    (h : ∀ i, letter (G e) (i+p) = letter (G e) i) : (G e).length ∣ p := by
  apply primitive (g := 2^e-1) (G_nonempty he) _ hp h
  rw [G_count he]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, G_odd he]
  decide

end Greedy.Dyadic
