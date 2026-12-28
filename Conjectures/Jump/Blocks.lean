module

public import Conjectures.Jump.Theorem
public import Conjectures.Greedy.Blocks

/-!
# Equal automaton states give equal aligned blocks

At any scale B=b^k, a b-automatic indicator has only finitely many
possible aligned blocks, uniformly in k. The first selected position of
a nonempty block is determined by the state reading the block number.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Jump

variable {b : ℕ} {a : ℕ → ℤ}

theorem blocks_of_automatic (h : Automatic b (fun n => Occurs a n)) :
    ∃ (σ : Type) (_ : Finite σ) (key : ℕ → σ),
      ∀ p q, key p = key q → ∀ k t : ℕ, t < b^k →
        (Occurs a (↑(b^k*p+t)) ↔ Occurs a (↑(b^k*q+t))) := by
  obtain ⟨hb,σ,fin,M,hm⟩ := h
  choose word hw using readDigits_surjective hb
  refine ⟨σ,fin,fun n => M.eval (word n),fun p q he k t ht => ?_⟩
  obtain ⟨w,z,hz,hw',hz'⟩ := equal_words hb M (u := word p) (v := word q) he k t ht
  rw [hw] at hw' hz'
  dsimp only at hm
  rw [← hw',← hz',← hm,← hm,DFA.mem_accepts,DFA.mem_accepts,hz]

def IsFirst (a : ℕ → ℤ) (B y : ℕ) : Prop :=
  Occurs a y ∧ ∀ z : ℕ, z < y → y ≤ z + B → ¬ Occurs a z

private theorem left_offset {x y B : ℕ} (hB : 0 < B) (hx : IsFirst a B x) (hy : IsFirst a B y)
    (agree : ∀ t < B, Occurs a (↑(B*(x/B)+t)) ↔ Occurs a (↑(B*(y/B)+t))) :
    y%B ≤ x%B := by
  have hx' := Nat.mod_lt x hB
  have hy' := Nat.mod_lt y hB
  by_contra! bad
  have he := Nat.div_add_mod y B
  have ho := (agree (x%B) hx').mp (by rw [Nat.div_add_mod]; exact hx.1)
  exact hy.2 _ (by omega) (by omega) ho

theorem offset_dvd {x y B : ℕ} (hB : 0 < B) (hx : IsFirst a B x) (hy : IsFirst a B y)
    (agree : ∀ t < B, Occurs a (↑(B*(x/B)+t)) ↔ Occurs a (↑(B*(y/B)+t))) :
    (B:ℤ) ∣ (x:ℤ)-y := by
  have he := le_antisymm (left_offset hB hy hx (fun _ ht => (agree _ ht).symm))
    (left_offset hB hx hy agree)
  refine ⟨((x/B:ℕ):ℤ)-↑(y/B),?_⟩
  rw [mul_sub,← Nat.cast_mul,← Nat.cast_mul]
  have h1 := Nat.div_add_mod x B
  have h2 := Nat.div_add_mod y B
  omega

end Greedy.Jump
