module

public import FollowUp.BilateralCoverage

/-!
# Reflection and the central block
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral
open Centers

def reflect (b : ℤ → ℤ) (i : ℤ) := -b (-1-i)
def block (b : ℤ → ℤ) (m i : ℕ) := b ((i:ℤ)-m)
def ThirdStep (b : ℤ → ℤ) := ∀ i, b (i+2) = b i+3

variable {a : ℕ → ℤ} {b : ℤ → ℤ} {m d e j : ℕ} {x y : ℤ}

theorem reflF (d : ℕ) (b : ℤ → ℤ) (k : ℤ) :
    leftSum d (reflect b) k = -leftSum d b (-1-k-d) := by
  unfold leftSum reflect
  rw [sub_add_cancel,show -1-(k+d)= -1-k-d by omega]
  omega

theorem reflG (h : j ≤ e) (b : ℤ → ℤ) (k : ℤ) :
    rightSum (e : ℕ) (e-j) (reflect b) k = -rightSum e j b (-1-k-e) := by
  unfold rightSum reflect
  rw [sub_add_cancel,show -1-(k+e)= -1-k-e by omega,
    show -1-(k+↑(e-j:ℕ))= -1-k-e+j by omega]
  omega

theorem Pattern.reverse (p : Pattern d e j b) (h : j ≤ e) :
    Pattern d e (e-j) (reflect b) := by
  constructor
  · intro i k lt
    exact neg_lt_neg (p.inc (by omega))
  · simpa [reflect] using p.right
  · simpa [reflect] using p.left
  · intro i
    have v := p.gap (-1-(i+1))
    rw [show -1-(i+1)+1= -1-i by omega] at v
    unfold reflect
    omega
  · intro k i
    rw [reflF,reflect,Ne,neg_inj]
    exact p.avoidF _ _
  · intro k i
    rw [reflG h,reflect,Ne,neg_inj]
    exact p.avoidG _ _
  intro z miss
  have no : ¬ Appears b (-z) := by
    rintro ⟨i,eq⟩
    exact miss ⟨-1-i,by rw [reflect,sub_sub_cancel,eq,neg_neg]⟩
  rcases p.cover _ no with ⟨i,eq⟩|⟨i,eq⟩
  · exact Or.inl ⟨-1-i-d,by rw [reflF,show -1-(-1-i-d)-d=i by omega,eq,neg_neg]⟩
  exact Or.inr ⟨-1-i-e,by rw [reflG h,show -1-(-1-i-e)-e=i by omega,eq,neg_neg]⟩

theorem reverse_thirds (p : ThirdStep (reflect b)) : ThirdStep b := by
  intro i
  have v := p (-1-i-2)
  simp only [reflect,sub_add_cancel,sub_sub_cancel,show -1-(-1-i-2)=i+2 by omega] at v
  omega

theorem Pattern.between (p : Pattern d e j b) (l : b y < x) (r : x < b (y+1)) :
    ¬ Appears b x := by
  rintro ⟨k,rfl⟩
  have := p.inc.lt_iff_lt.mp l
  have := p.inc.lt_iff_lt.mp r
  omega

theorem Pattern.negative (p : Pattern d e j b) (l : x < 0) : b x < 0 :=
  (p.inc.monotone (show x ≤ -1 by omega)).trans_lt p.left

theorem Pattern.positive (p : Pattern d e j b) (l : 0 ≤ x) : 0 < b x :=
  p.right.trans_le (p.inc.monotone l)

theorem Pattern.within (p : Pattern d e j b) {k : ℕ} (le : k ≤ m)
    (lo : b (-m:ℤ) ≤ x) (hi : x ≤ b ((m:ℤ)-1)) (l : x ≤ b y+b (y+k) ∨ 0 ≤ y+k)
    (r : b y+b (y+k) ≤ x ∨ y < 0) : -(m:ℤ) ≤ y ∧ y+k < m := by
  constructor
  · by_contra! u
    have := p.inc u
    have := p.negative (show y+k<0 by omega)
    omega
  by_contra! u
  have := p.inc (show (m:ℤ)-1 < y+k by omega)
  have := p.positive (show 0 ≤ y by omega)
  omega

end Greedy.Bilateral
