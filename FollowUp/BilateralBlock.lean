module

public import FollowUp.BilateralReversal
public import FollowUp.ColumnSoundness

/-!
# A two-sided configuration passes the same finite test

The auxiliary lemmas also let us read off the surviving central entries.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral
open Centers Columns

variable {b : ℤ → ℤ} {m d e j i r : ℕ} {x y : ℤ}

theorem blockF (m d k : ℕ) (b : ℤ → ℤ) :
    first d (block b m) k = leftSum d b ((k:ℤ)-m) := by
  unfold first block leftSum
  rw [show (↑(k+d:ℕ):ℤ)-m=k-(m:ℤ)+d by omega]

theorem blockG (m e j k : ℕ) (b : ℤ → ℤ) :
    second e j (block b m) k = rightSum e j b ((k:ℤ)-m) := by
  unfold second block rightSum
  rw [show (↑(k+e:ℕ):ℤ)-m=k-(m:ℤ)+e by omega,show (↑(k+j:ℕ):ℤ)-m=k-(m:ℤ)+j by omega]

theorem Pattern.local_test (p : Pattern d e j b) (pm : 0 < m) (fd : d ≤ m)
    (ge : e ≤ m) (le : j ≤ e) : Possible m d e j (block b m) := by
  have up : StrictMono (block b m) := by
    intro z w lt
    exact p.inc (by omega)
  refine ⟨up,?_,?_,?_,?_,?_,?_⟩
  · intro n
    rw [block,block,show (↑(n+1:ℕ):ℤ)-m=n-(m:ℤ)+1 by omega]
    exact p.gap _
  · rw [block,show (↑(m-1:ℕ):ℤ)-m= -1 by omega]; exact p.left
  · rw [block,sub_self]; exact p.right
  · intro n k
    rw [blockF]
    exact p.avoidF _ _
  · intro n k
    rw [blockG]
    exact p.avoidG _ _
  intro n hn z lo hi
  have l : b (-m:ℤ) ≤ z := by
    have := (up.monotone (Nat.zero_le n)).trans lo.le
    simpa [block] using this
  have u : z ≤ b ((m:ℤ)-1) := by
    have := hi.le.trans (up.monotone (show n+1 ≤ 2*m-1 by omega))
    rwa [block,show (↑(2*m-1:ℕ):ℤ)-m=(m:ℤ)-1 by omega] at this
  rw [block,show (↑(n+1:ℕ):ℤ)-m=n-(m:ℤ)+1 by omega] at hi
  rcases p.cover z (p.between lo hi) with ⟨k,eq⟩|⟨k,eq⟩
  · unfold leftSum at eq
    have := p.within (y := k) fd l u (Or.inl eq.ge) (Or.inl eq.le)
    exact Or.inl ⟨(k+m).toNat,by omega,by rw [blockF,show (↑(k+m).toNat:ℤ)-m=k by omega]; exact eq⟩
  have h1 : z ≤ b k+b (k+e) ∨ 0 ≤ k+e := by
    unfold rightSum at eq
    by_cases t : k+e < 0
    · have := p.negative (show k+j < 0 by omega)
      omega
    omega
  have h2 : b k+b (k+e) ≤ z ∨ k < 0 := by
    unfold rightSum at eq
    by_cases t : k < 0
    · omega
    have := p.positive (show 0 ≤ k+j by omega)
    omega
  have := p.within ge l u h1 h2
  exact Or.inr ⟨(k+m).toNat,by omega,by rw [blockG,show (↑(k+m).toNat:ℤ)-m=k by omega]; exact eq⟩

theorem Pattern.encodes (p : Pattern d e j b) (pm : 0 < m) (sm : m ≤ 4)
    (fd : d ≤ m) (ge : e ≤ m) (le : j ≤ e) :
    ∃ r, Encoding m d e j (block b m) r ∧ (allowed m d e j).testBit r = true := by
  obtain ⟨r,u⟩ := encode (p.local_test pm fd ge le) pm sm
  exact ⟨r,u,u.survives le⟩

theorem decoded (p : Encoding m d e j (block b m) r) (hi : i < 2*m) :
    b ((i:ℤ)-m) = (read r (offset m i):ℤ) - read r (center m) := by
  have := (p.read_offset hi).2
  have := p.read_center.2
  unfold block at *
  omega

end Greedy.Bilateral
