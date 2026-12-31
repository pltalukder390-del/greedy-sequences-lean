module

public import FollowUp.MixedWalk

/-!
# Scanning up to the next pair sum
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Exact
open Finset Several

namespace Board

variable {B : Board} {a : ℕ → ℤ} {i j p q k b n : ℕ} {s : ℤ}

/-- Interior trials before the next positive mark. A nonzero terminal
code certifies that the whole requested subinterval has been checked. -/
theorem scan (v : B.Valid) (r : Pathway a) (hb : b<B.blocks)
    (start : B.At a s (B.code b 0)) (young : B.code b 0%16≤9)
    (width : n≤17) (live : B.code b n≠0)
    (clear : ∀ (t : ℕ), 0<t → t≤n → ∀ j, markP a j≠s+t) :
    B.At a (s+n) (B.code b n) ∧ B.code b n%16≤9 := by
  induction n with
  | zero => simpa using And.intro start young
  | succ n ih =>
    have m := v.sweeps b hb n (by omega) live
    have prev := ih (by omega) m.1.ne' (fun t ht l => clear t ht (by omega))
    constructor
    · rw [Nat.cast_succ,← add_assoc]
      apply prev.1.move r _ m
      intro j
      rw [add_assoc,← Nat.cast_succ]
      exact clear _ (by omega) le_rfl j
    obtain ⟨_,age,t⟩ := m
    split at t
    · omega
    have := t.1
    omega

theorem between (r : Pathway a) (i : ℕ) (t : ℤ)
    (lo : markP a i<t) (hi : t<markP a (i+1)) (j : ℕ) :
    markP a j≠t := by
  rcases le_or_gt j i with l|l
  · exact (((markP_mono r).monotone l).trans_lt lo).ne
  exact (hi.trans_le ((markP_mono r).monotone (show i+1≤j by omega))).ne'

theorem cross (v : B.Valid) (r : Pathway a) (hi : i<B.size)
    (cur : B.At a (markP a b) (B.node i))
    (arc : B.Edge (B.parent i) k q)
    (span : markP a (b+1) = markP a b + ↑(B.len (B.parent i)+k))
    (short : B.len (B.parent i)≤9) :
    ∃ j<B.size, B.parent j=q ∧ B.At a (markP a (b+1)) (B.node j) := by
  obtain ⟨l,_,t,w⟩ := v.relation i hi
  obtain ⟨kp,ks,len,d,hd,edge⟩ := arc
  obtain ⟨small,par,c⟩ := w d hd
  rw [edge] at par c
  rw [len] at c
  have good := (v.relation _ small).2.1
  let n := B.len (B.parent i)+k-1
  have last : markP a (b+1) = markP a b+↑n+1 := by unfold n; omega
  have trace := scan (s:=markP a b) (n:=n) v r l cur t (by unfold n; omega)
    (by unfold n; omega) (by
      intro z hz lt j
      exact between r b _ (by omega) (by omega) j)
  refine ⟨_,small,par,?_⟩
  rw [c,last]
  exact trace.1.skip (by have := trace.2; omega)
    (fun j => by rw [← last]; exact (safeP r j _).symm)

end Board

end Greedy.Mixed.Exact
