module

public import FollowUp.Access

/-!
# A separating suffix for every pair of distinct residues

After a suffix 17 the number is always missing. From a missing number
y the suffix 37 gives a missing number precisely when m divides y. To
separate two residue classes, first append enough digits to arrange
that the 17-suffix lands in class zero for one of them.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Decimal
open Several

variable {m : ℕ} {a : ℕ → ℤ} {σ : Type} {M : DFA (Fin 10) σ}
  {u v : ℕ}

def Meet (M : DFA (Fin 10) σ) (u v : ℕ) : Prop :=
  ∃ ds es, readDigits ds = u ∧ readDigits es = v ∧ M.eval ds = M.eval es

theorem Meet.same (eq : Meet M u v) (recog : Reads M a) :
    Occurs a u ↔ Occurs a v := by
  obtain ⟨ds,es,rfl,rfl,e⟩ := eq
  rw [← recog,← recog,DFA.mem_accepts,DFA.mem_accepts,e]

theorem Meet.append (eq : Meet M u v) (r : ℕ) (hr : r < 10) :
    Meet M (10*u+r) (10*v+r) := by
  obtain ⟨ds,es,rfl,rfl,e⟩ := eq
  exact ⟨ds++[⟨r,hr⟩],es++[⟨r,hr⟩],readDigits_append _ _,readDigits_append _ _,
    by rw [DFA.eval_append_singleton,DFA.eval_append_singleton,e]⟩

theorem Meet.pad (eq : Meet M u v) (l y : ℕ) (lt : y < 10^l) :
    Meet M (10^l*u+y) (10^l*v+y) := by
  induction l generalizing y with
  | zero =>
    rw [show y = 0 by simpa using lt]
    simpa using eq
  | succ l ih =>
    have small : y/10 < 10^l := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      rwa [pow_succ] at lt)
    have f (x : ℕ) : 10^(l+1)*x+y = 10*(10^l*x+y/10) + y%10 := by
      rw [pow_succ',mul_assoc]
      omega
    rw [f u,f v]
    exact (ih (y/10) small).append (y%10) (Nat.mod_lt _ (by decide))

theorem test37 (hm : m%10 = 3) (h : Process m a) {y : ℕ}
    (hy : 0 < y) (miss : ¬ Occurs a y) :
    ¬ Occurs a ↑(100*y+37) ↔ m ∣ y := by
  push_cast
  rw [show 100*(y:ℤ)+37 = 10*(10*y+3)+7 by ring,miss7 hm h (by omega)]
  constructor
  · rintro (d|⟨z,hz,e⟩)
    · have no := (miss4 hm h (x := y) (by omega)).mpr ⟨by omega,miss⟩
      exact (no (by rw [show 10*(y:ℤ)+4 = 10*y+3+1 by ring]; exact d.2)).elim
    exact Int.natCast_dvd_natCast.mp ⟨z,by omega⟩
  rintro ⟨z,rfl⟩
  exact Or.inr ⟨z,Int.natCast_nonneg _,by push_cast; rfl⟩

theorem Meet.residue (eq : Meet M u v) (hm : m%10 = 3) (h : Process m a)
    (recog : Reads M a) : u%m = v%m := by
  have p : 0 < m := by omega
  have cop := prime_to_hundred hm
  obtain ⟨r,hr⟩ := affine_residue p cop (100*(10^m*u)+17) ⟨0,p⟩
  have su : m ∣ 100*(10^m*u+r.val)+17 := by
    rw [Nat.dvd_iff_mod_eq_zero,show 100*(10^m*u+r.val)+17 =
      100*r.val+(100*(10^m*u)+17) by ring]
    exact hr
  have padded := eq.pad m r.val (r.isLt.trans (Nat.lt_pow_self (by decide : 1 < (10:ℕ))))
  have end17 := padded.pad 2 17 (by decide)
  have check := not_congr ((end17.pad 2 37 (by decide)).same recog)
  simp only [show (10:ℕ)^2 = 100 by decide] at check
  rw [test37 hm h (by omega) (missing17 hm h _),
    test37 hm h (by omega) (missing17 hm h _)] at check
  have sv := check.mp su
  have line := (Nat.modEq_zero_iff_dvd.mpr su).trans (Nat.modEq_zero_iff_dvd.mpr sv).symm
  have mid := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 17) line)
  exact Nat.ModEq.cancel_left_of_coprime ((prime_to_ten hm).pow_right m)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl r.val) mid)

theorem Meet.refines (eq : Meet M u v) (hm : m%10 = 3) (h : Process m a)
    (recog : Reads M a) (p : 0 < m) : state p a u = state p a v := by
  have zero (n : ℕ) : Occurs a ↑(10*n+0) ↔ n ≠ 0 := by
    constructor
    · rintro ⟨j,e⟩
      have := h.pos j
      omega
    exact fun hn => hit p h (by omega) (by unfold End; omega)
  have nz := (eq.append 0 (by decide)).same recog
  rw [zero,zero] at nz
  rw [equal_state hm h p]
  refine ⟨not_iff_not.mp nz,eq.residue hm h recog,eq.same recog,?_⟩
  have seven := not_congr ((eq.append 7 (by decide)).same recog)
  push_cast at seven
  rw [miss7 hm h (by omega),miss7 hm h (by omega)] at seven
  exact seven

/-- Lower bound for any finite DFA accepting all decimal words, including
those with leading zeros and the empty word. -/
theorem lower [Fintype σ] (hm : m%10 = 3) (h : Process m a) (recog : Reads M a) :
    3*m+1 ≤ Fintype.card σ := by
  have p : 0 < m := by omega
  have cover (s : State m) : ∃ ds : List (Fin 10), state p a (readDigits ds) = s := by
    obtain ⟨n,hn⟩ := accessible hm h p s
    obtain ⟨ds,rfl⟩ := readDigits_surjective (by decide : 2 ≤ 10) n
    exact ⟨ds,hn⟩
  choose word hw using cover
  let f (s : State m) := M.eval (word s)
  have inj : Function.Injective f := by
    intro s t e
    have meet : Meet M (readDigits (word s)) (readDigits (word t)) :=
      ⟨_,_,rfl,rfl,e⟩
    exact (hw s).symm.trans ((meet.refines hm h recog p).trans (hw t))
  rw [← card_state]
  exact Fintype.card_le_of_injective f inj

theorem exact_size (hm : m%10 = 3) (h : Process m a) :
    (∃ (T : Type) (_ : Fintype T) (D : DFA (Fin 10) T),
      Fintype.card T = 3*m+1 ∧ Reads D a) ∧
    (∀ (T : Type) [Fintype T] (D : DFA (Fin 10) T), Reads D a → 3*m+1 ≤ Fintype.card T) := by
  obtain ⟨D,read⟩ := upper hm h
  exact ⟨⟨State m,inferInstance,D,card_state m,read⟩,fun _ _ _ ok => lower hm h ok⟩

end Greedy.Decimal
