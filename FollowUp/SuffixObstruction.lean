module

public import Conjectures.Greedy.Automatic

/-!
# A finite-state obstruction via suffixes of equal width

At a fixed digit width, a suffix can do no more than specify the set
of states from which it leads to acceptance. This gives a bound uniform
in the width, even if the machine reads most significant digits first.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy

def Separated (P : ℕ → Prop) (M n : ℕ) :=
  ∃ r : ℕ → ℕ, (∀ i, i < n → r i < M) ∧
    ∀ i j, j < i → i < n → ∃ x : ℕ, ¬ (P (M*x+r i) ↔ P (M*x+r j))

theorem fixed_suffix {b : ℕ} (hb : 2 ≤ b) {r k : ℕ} (lt : r < b^k) :
    ∃ u : List (Fin b), u.length=k ∧
      ∀ w, readDigits (w++u) = b^k*readDigits w+r := by
  induction k generalizing r with
  | zero =>
    have e : r = 0 := by rw [pow_zero] at lt; omega
    exact ⟨[],rfl,fun w => by simp [e]⟩
  | succ k ih =>
    rw [pow_succ] at lt
    have pos : 0 < b := by omega
    obtain ⟨u,hu,h⟩ := ih ((Nat.div_lt_iff_lt_mul pos).mpr lt)
    refine ⟨u++[⟨r%b,Nat.mod_lt _ pos⟩],by simp [hu],?_⟩
    intro w
    rw [← List.append_assoc,readDigits_append,h,pow_succ',mul_assoc,mul_add,add_assoc]
    exact congrArg (b*(b^k*readDigits w) + ·) (Nat.div_add_mod r b)

theorem bounded_suffixes {P : ℕ → Prop} {b : ℕ} (h : Automatic b P) :
    ∃ N : ℕ, ∀ k, ¬ Separated P (b^k) N := by
  classical
  obtain ⟨hb,σ,fin,D,ok⟩ := h
  let : Fintype σ := Fintype.ofFinite σ
  let N := Fintype.card (Set σ)+1
  refine ⟨N,?_⟩
  rintro k ⟨r,valid,dist⟩
  have exists_word (i : Fin N) := fixed_suffix hb (valid i i.isLt)
  choose u _ key using exists_word
  let accept (i : Fin N) : Set σ := {s | D.evalFrom s (u i) ∈ D.accept}
  have apart (i j : Fin N) (lt : j.val < i.val) (e : accept i = accept j) : False := by
    obtain ⟨x,v⟩ := dist i j lt i.isLt
    obtain ⟨w,rfl⟩ := readDigits_surjective hb x
    apply v
    rw [← key i w,← key j w,← ok,← ok,DFA.mem_accepts,DFA.mem_accepts,
      DFA.eval,DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    exact Set.ext_iff.mp e (D.eval w)
  have inj : Function.Injective accept := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|eq|l
    · exact (apart j i l e.symm).elim
    · exact Fin.ext eq
    exact (apart i j l e).elim
  have card := Fintype.card_le_of_injective accept inj
  rw [Fintype.card_fin] at card
  exact Nat.not_succ_le_self _ card

theorem nonautomatic_of_separated {P : ℕ → Prop} {b : ℕ}
    (many : ∀ N, ∃ k, Separated P (b^k) N) : ¬ Automatic b P := by
  intro aut
  obtain ⟨N,h⟩ := bounded_suffixes aut
  obtain ⟨k,t⟩ := many N
  exact h k t

end Greedy
