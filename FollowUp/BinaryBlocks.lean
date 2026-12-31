module

public import FollowUp.BitMachine
public import FollowUp.BinaryRules
public import FollowUp.GapWitnesses

/-!
# A local certificate for the 19-state binary word

Eleven input bits are related by four equations. Only the first four
membership values have to be supplied separately.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary
open ShortGaps Several

abbrev isolated (l c r : Prop) : Prop := l ∧ ¬c ∧ r

abbrev Block (l c r p d e z b₀ b₁ b₂ b₃ : Prop) : Prop :=
  (¬ b₀ ↔ isolated p d e) ∧
  (¬ b₁ ↔ (d ↔ e) ∨ (¬l ∧ ¬c)) ∧
  (¬ b₂ ↔ isolated d e z ∨ isolated l c r) ∧
  (¬ b₃ ↔ (e ↔ z) ∨ (c ∧ r))

def Laws (P : ℤ → Prop) (x : ℤ) :=
  Block (P (x-1)) (P x) (P (x+1)) (P (2*x-1)) (P (2*x)) (P (2*x+1)) (P (2*x+2))
    (P (4*x)) (P (4*x+1)) (P (4*x+2)) (P (4*x+3))

variable {a : ℕ → ℤ} {x : ℤ} {Q : Type}

theorem laws (h : Process a) (p : 0 < x) : Laws (Occurs a) x := by
  refine ⟨miss_four h p,?_,?_,?_⟩
  · rw [miss h (by omega),T_one h p,show 4*x+1=2*(2*x)+1 by omega,S_odd h (by omega)]
  · rw [miss_two h p.le,Isolated,add_sub_cancel_right,show 2*x+1+1=2*x+2 by omega]
    rfl
  rw [miss h (by omega),T_three h,show 4*x+3=2*(2*x+1)+1 by omega,S_odd h (by omega),
    show 2*x+1+1=2*x+2 by omega]

theorem law_unique {P R : ℤ → Prop} (p : ∀ x, 0 < x → Laws P x)
    (r : ∀ x, 0 < x → Laws R x) (init : ∀ x, 0 ≤ x → x < 4 → (P x ↔ R x)) :
    ∀ n : ℕ, P n ↔ R n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases base : (n:ℤ) < 4
    · exact init _ (by omega) base
    let x : ℤ := (n:ℤ)/4
    have pos : 0 < x := by unfold x; omega
    have lo : 4*x ≤ n := by unfold x; omega
    have hi : (n:ℤ) < 4*x+4 := by unfold x; omega
    have prev (t : ℤ) (l : 0 ≤ t) (u : t < n) : P t ↔ R t := by
      simpa only [Int.toNat_of_nonneg l] using ih t.toNat (by omega)
    have b := p x pos
    unfold Laws at b
    rw [prev (x-1) (by omega) (by omega),prev x (by omega) (by omega),
      prev (x+1) (by omega) (by omega),prev (2*x-1) (by omega) (by omega),
      prev (2*x) (by omega) (by omega),prev (2*x+1) (by omega) (by omega)] at b
    have c := r x pos
    apply not_iff_not.mp
    by_cases e : (n:ℤ)=4*x
    · rw [e]; exact b.1.trans c.1.symm
    rw [prev (2*x+2) (by omega) (by omega)] at b
    rcases (show (n:ℤ)=4*x+1 ∨ (n:ℤ)=4*x+2 ∨ (n:ℤ)=4*x+3 by omega) with
      t|t|t <;> rw [t]
    · exact b.2.1.trans c.2.1.symm
    · exact b.2.2.1.trans c.2.2.1.symm
    exact b.2.2.2.trans c.2.2.2.symm

namespace Machine

def pred (M : Machine Q) (x : ℤ) : Prop := M.word x.toNat = true

abbrev yes (M : Machine Q) (s : Q) := M.output s = true

abbrev test (M : Machine Q) (t : Triple Q) :=
  Block (M.yes t.l) (M.yes t.c) (M.yes t.r)
    (M.yes (M.right t.l)) (M.yes (M.left t.c)) (M.yes (M.right t.c)) (M.yes (M.left t.r))
    (M.yes (M.left (M.left t.c))) (M.yes (M.right (M.left t.c)))
    (M.yes (M.left (M.right t.c))) (M.yes (M.right (M.right t.c)))

theorem compatible (M : Machine Q) (ts : List (Triple Q)) (cl : M.Closure ts)
    (localTest : ∀ t ∈ ts, M.test t) (x : ℤ) (pos : 0 < x) : Laws M.pred x := by
  have ok := localTest _ (M.covered cl x.toNat (by omega))
  unfold Laws pred word
  rw [show (x-1).toNat=x.toNat-1 by omega,show (x+1).toNat=x.toNat+1 by omega,
    show (2*x-1).toNat=2*(x.toNat-1)+1 by omega,show (2*x).toNat=2*x.toNat by omega,
    show (2*x+1).toNat=2*x.toNat+1 by omega,show (2*x+2).toNat=2*(x.toNat+1) by omega,
    show (4*x).toNat=2*(2*x.toNat) by omega,show (4*x+1).toNat=2*(2*x.toNat)+1 by omega,
    show (4*x+2).toNat=2*(2*x.toNat+1) by omega,show (4*x+3).toNat=2*(2*x.toNat+1)+1 by omega]
  simp only [M.odd,M.even]
  exact ok

abbrev Start (M : Machine Q) := ¬ M.pred 0 ∧ M.pred 1 ∧ M.pred 2 ∧ ¬ M.pred 3

theorem certify (M : Machine Q) (ts : List (Triple Q)) (cl : M.Closure ts)
    (localTest : ∀ t ∈ ts, M.test t) (small : M.Start) (h : Process a) (n : ℕ) :
    Occurs a n ↔ M.word n = true := by
  suffices Occurs a n ↔ M.pred n by simpa [pred] using this
  refine law_unique (fun _ => laws h) (M.compatible ts cl localTest) ?_ n
  intro x lo hi
  have c := checked h s_rule t_rule rfl rfl (n := 2)
    (b := entries [1,2,4]) (by decide +kernel)
  have u : a 1 = 2 := c 1 (by decide)
  have v : a (1+1) = 4 := c 2 (by decide)
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 by omega) with e|e|e|e <;> subst x
  · exact iff_of_false (fun y => (lt_irrefl _ (occurs_pos h y))) small.1
  · exact iff_of_true ⟨0,h.first⟩ small.2.1
  · exact iff_of_true ⟨1,u⟩ small.2.2.1
  exact iff_of_false (h.between (i := 1) (by omega) (by omega)) small.2.2.2

end Machine
end Greedy.Binary
