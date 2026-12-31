module

public import FollowUp.BilateralGrow

/-!
# Nested finite solutions

The limit is pointwise constant on every finite index interval from a
sufficiently large stage on. This avoids any compactness assumption.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral

variable {d e j l r m : ℕ} {b c : ℤ → ℤ}

theorem Slice.same (s : Slice d e j l r b) (le : j ≤ e)
    (h : ∀ i : ℤ, -↑l ≤ i → i < r → c i=b i) (pl : 0 < l) (pr : 0 < r) :
    Slice d e j l r c := by
  constructor
  · intro i k lo lt hi
    rw [h i lo (by omega),h k (by omega) hi]
    exact s.inc i k lo lt hi
  · rw [h _ (by omega) (by omega)]; exact s.left
  · rw [h _ (by omega) (by omega)]; exact s.right
  · intro i lo hi u
    rw [h _ lo hi] at u
    exact s.avoid _ lo hi (u.later le le_rfl le_rfl h)
  intro i lo hi x a z
  rw [h _ lo (by omega)] at a
  rw [h _ (by omega) hi] at z
  exact (s.cover _ lo hi _ a z).later le le_rfl le_rfl (fun _ v w => (h _ v w).symm)

theorem Slice.limit (s : Slice d e j m m b) (le : j ≤ e) (pos : 0 < m) (fd : d ≤ m)
    (ge : e ≤ m) : ∃ c, (∀ t : ℕ, Slice d e j (m+t) (m+t) c) ∧
      ∀ i : ℤ, -↑m ≤ i → i < m → c i=b i := by
  classical
  let Stage (t : ℕ) := {u : ℤ → ℤ // Slice d e j (m+t) (m+t) u}
  have grow (t : ℕ) (x : Stage t) : ∃ y : Stage (t+1),
      ∀ i : ℤ, -↑(m+t:ℕ) ≤ i → i < ↑(m+t:ℕ) → y.val i=x.val i := by
    obtain ⟨c,hc,v⟩ := x.property.enlarge le (by omega) (by omega) (by omega)
    exact ⟨⟨c,hc⟩,v⟩
  let chain (t : ℕ) := Nat.rec (motive := Stage) ⟨b,s⟩
    (fun n y => Classical.choose (grow n y)) t
  have step (t : ℕ) (i : ℤ) (lo : -↑(m+t:ℕ) ≤ i) (hi : i < ↑(m+t:ℕ)) :
      (chain (t+1)).val i=(chain t).val i :=
    Classical.choose_spec (grow t (chain t)) _ lo hi
  have stable (t u : ℕ) (h : t ≤ u) (i : ℤ) (lo : -↑(m+t:ℕ) ≤ i)
      (hi : i < ↑(m+t:ℕ)) : (chain u).val i=(chain t).val i := by
    induction u,h using Nat.le_induction with
    | base => rfl
    | succ u h ih => rw [step u i (by omega) (by omega),ih]
  let c := fun i : ℤ => (chain i.natAbs).val i
  have v (t : ℕ) (i : ℤ) (lo : -↑(m+t:ℕ) ≤ i) (hi : i < ↑(m+t:ℕ)) :
      c i=(chain t).val i := by
    rcases le_total t i.natAbs with h|h
    · exact stable _ _ h i lo hi
    exact (stable _ _ h i (by omega) (by omega)).symm
  exact ⟨c,fun t => (chain t).property.same le (v t) (by omega) (by omega),v 0⟩

structure AllSlices (d e j m : ℕ) (c : ℤ → ℤ) : Prop where
  pos : 0 < m
  valid : ∀ t : ℕ, Slice d e j (m+t) (m+t) c

namespace AllSlices

variable (p : AllSlices d e j m c)
include p

theorem inc : StrictMono c := by
  intro i k lt
  have := p.pos
  exact (p.valid (i.natAbs+k.natAbs)).inc _ _ (by omega) lt (by omega)

theorem avoidF (k i : ℤ) : leftSum d c k ≠ c i := by
  intro eq
  have := p.pos
  apply (p.valid (i.natAbs+k.natAbs+d)).avoid i (by omega) (by omega)
  exact Or.inl ⟨k,by omega,by omega,eq⟩

theorem avoidG (k i : ℤ) : rightSum e j c k ≠ c i := by
  intro eq
  have := p.pos
  apply (p.valid (i.natAbs+k.natAbs+e)).avoid i (by omega) (by omega)
  exact Or.inr ⟨k,by omega,by omega,eq⟩

theorem interior (i x : ℤ) (lo : c i < x) (hi : x < c (i+1)) :
    (∃ k, leftSum d c k=x) ∨ (∃ k, rightSum e j c k=x) := by
  rcases (p.valid (i.natAbs+2)).cover i (by omega) (by omega) _ lo hi with
    ⟨k,_,_,eq⟩|⟨k,_,_,eq⟩
  · exact Or.inl ⟨k,eq⟩
  exact Or.inr ⟨k,eq⟩

end AllSlices
end Greedy.Bilateral
