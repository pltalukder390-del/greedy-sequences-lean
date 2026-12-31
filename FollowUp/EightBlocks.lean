module

public import FollowUp.BinaryBlocks
public import FollowUp.DoubleHoles

/-!
# Five equations for the word of (1,3) and (4,4)

Three equations handle nonmultiples of four. Two more invert four
times a sum according to the parity of that sum.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary
open ShortGaps Several

abbrev Eight (l c r b₁ b₂ b₃ d₀ d₄ : Prop) : Prop :=
  (¬ b₁ ↔ ¬ l ∧ ¬ c) ∧ (¬ b₂ ↔ isolated l c r) ∧ (¬ b₃ ↔ c ∧ r) ∧
  (¬ d₀ ↔ isolated l c r) ∧ (¬ d₄ ↔ (c ↔ r))

def Laws8 (P : ℤ → Prop) (x : ℤ) :=
  Eight (P (x-1)) (P x) (P (x+1))
    (P (4*x+1)) (P (4*x+2)) (P (4*x+3)) (P (8*x)) (P (8*x+4))

variable {a : ℕ → ℤ} {x : ℤ} {Q : Type}

theorem onlyT (h : Run T U a) (pos : 0 < x) (rem : x%4 ≠ 0) :
    ¬ Occurs a x ↔ Output T a x := by
  rw [h.hole t_rule.forward u_rule.forward pos]
  apply or_iff_left
  rintro ⟨j,e⟩
  rw [valU] at e
  omega

theorem onlyU (h : Run T U a) (pos : 0 < x) :
    ¬ Occurs a (4*x) ↔ Output S a x := by
  have small : Bounded T U a := ⟨h,gapTU h⟩
  rw [h.hole t_rule.forward u_rule.forward (by omega),or_iff_right (small.T_zero x),u_sum]

theorem laws8 (h : Run T U a) (p : 0 < x) : Laws8 (Occurs a) x := by
  have small : Bounded T U a := ⟨h,gapTU h⟩
  refine ⟨(onlyT h (by omega) (by omega)).trans (small.T_one p),
    (onlyT h (by omega) (by omega)).trans (small.T_two x),
    (onlyT h (by omega) (by omega)).trans (small.T_three x),?_,?_⟩
  · rw [show 8*x=4*(2*x) by omega,onlyU h (by omega),small.S_even]
    rfl
  rw [show 8*x+4=4*(2*x+1) by omega,onlyU h (by omega),small.S_odd p]

theorem law8_unique {P R : ℤ → Prop} (p : ∀ x, 0 < x → Laws8 P x)
    (r : ∀ x, 0 < x → Laws8 R x) (init : ∀ x, 0 ≤ x → x < 8 → (P x ↔ R x)) :
    ∀ n : ℕ, P n ↔ R n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases base : (n:ℤ) < 8
    · exact init _ (by omega) base
    have prev (t : ℤ) (l : 0 ≤ t) (u : t < n) : P t ↔ R t := by
      simpa only [Int.toNat_of_nonneg l] using ih t.toNat (by omega)
    have same (x : ℤ) (l : 0 < x) (u : x+1 < n) :
        Eight (R (x-1)) (R x) (R (x+1))
          (P (4*x+1)) (P (4*x+2)) (P (4*x+3)) (P (8*x)) (P (8*x+4)) := by
      have b := p x l
      unfold Laws8 at b
      rw [prev (x-1) (by omega) (by omega),prev x (by omega) (by omega),
        prev (x+1) (by omega) u] at b
      exact b
    apply not_iff_not.mp
    by_cases div : (n:ℤ)%4 = 0
    · let x := (n:ℤ)/8
      have pos : 0 < x := by unfold x; omega
      have b := (same x pos (by unfold x; omega)).2.2.2
      have c := (r x pos).2.2.2
      rcases (show (n:ℤ)=8*x ∨ (n:ℤ)=8*x+4 by unfold x; omega) with e|e <;> rw [e]
      · exact b.1.trans c.1.symm
      exact b.2.trans c.2.symm
    let x := (n:ℤ)/4
    have pos : 0 < x := by unfold x; omega
    have b := same x pos (by unfold x; omega)
    have c := r x pos
    rcases (show (n:ℤ)=4*x+1 ∨ (n:ℤ)=4*x+2 ∨ (n:ℤ)=4*x+3 by unfold x; omega) with
      e|e|e <;> rw [e]
    · exact b.1.trans c.1.symm
    · exact b.2.1.trans c.2.1.symm
    exact b.2.2.1.trans c.2.2.1.symm

namespace Machine

abbrev test8 (M : Machine Q) (t : Triple Q) :=
  Eight (M.yes t.l) (M.yes t.c) (M.yes t.r)
    (M.yes (M.right (M.left t.c))) (M.yes (M.left (M.right t.c)))
    (M.yes (M.right (M.right t.c))) (M.yes (M.left (M.left (M.left t.c))))
    (M.yes (M.left (M.left (M.right t.c))))

theorem compatible8 (M : Machine Q) (ts : List (Triple Q)) (cl : M.Closure ts)
    (localTest : ∀ t ∈ ts, M.test8 t) (x : ℤ) (pos : 0 < x) : Laws8 M.pred x := by
  have ok := localTest _ (M.covered cl x.toNat (by omega))
  unfold Laws8 pred word
  rw [show (x-1).toNat=x.toNat-1 by omega,show (x+1).toNat=x.toNat+1 by omega,
    show (4*x+1).toNat=2*(2*x.toNat)+1 by omega,show (4*x+2).toNat=2*(2*x.toNat+1) by omega,
    show (4*x+3).toNat=2*(2*x.toNat+1)+1 by omega,show (8*x).toNat=2*(2*(2*x.toNat)) by omega,
    show (8*x+4).toNat=2*(2*(2*x.toNat+1)) by omega]
  simp only [M.odd,M.even]
  exact ok

abbrev Start8 (M : Machine Q) := ¬ M.pred 0 ∧ M.pred 1 ∧ M.pred 2 ∧ M.pred 3 ∧
  M.pred 4 ∧ M.pred 5 ∧ M.pred 6 ∧ ¬ M.pred 7

theorem certify8 (M : Machine Q) (ts : List (Triple Q)) (cl : M.Closure ts)
    (localTest : ∀ t ∈ ts, M.test8 t) (small : M.Start8) (h : Run T U a) (n : ℕ) :
    Occurs a n ↔ M.word n = true := by
  suffices Occurs a n ↔ M.pred n by simpa [pred] using this
  refine law8_unique (fun _ => laws8 h) (M.compatible8 ts cl localTest) ?_ n
  intro x lo hi
  have c := checked h t_rule u_rule rfl rfl (n := 6)
    (b := entries [1,2,3,4,5,6,8]) (by decide +kernel)
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := small
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 by omega) with
    e|e|e|e|e|e|e|e <;> subst x
  · exact iff_of_false (by rintro ⟨i,eq⟩; have := h.pos i; omega) v0
  · exact iff_of_true ⟨0,h.first⟩ v1
  · exact iff_of_true ⟨1,c 1 (by decide)⟩ v2
  · exact iff_of_true ⟨2,c 2 (by decide)⟩ v3
  · exact iff_of_true ⟨3,c 3 (by decide)⟩ v4
  · exact iff_of_true ⟨4,c 4 (by decide)⟩ v5
  · exact iff_of_true ⟨5,c 5 (by decide)⟩ v6
  have u : a 5 = 6 := c 5 (by decide)
  have v : a (5+1) = 8 := c 6 (by decide)
  exact iff_of_false (h.between (i := 5) (by omega) (by omega)) v7

end Machine
end Greedy.Binary
