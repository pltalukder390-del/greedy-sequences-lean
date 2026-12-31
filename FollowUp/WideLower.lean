module

public import FollowUp.WideCompact

/-!
# Exact binary state complexity from a verified quotient
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.DyadicPair
open Finset Several Ternary

namespace Compact
variable {C : Pages} {S : Compact} {i j n : ℕ}

def key (C : Pages) (n : ℕ) := C.project (C.table.state n)

namespace Valid

theorem lt (v : S.Valid C) (e : i<j) (l : j<S.size) : S.sorted i<S.sorted j := by
  induction j,e using Nat.le_induction with
  | base => exact (v.small i (by omega)).2.2.2.1 l
  | succ j _ ih => exact lt_trans (ih (by omega)) ((v.small j (by omega)).2.2.2.1 l)

theorem inj (v : S.Valid C) (a : i<S.size) (b : j<S.size)
    (e : S.number i=S.number j) : i=j := by
  obtain ⟨_,li,ri,_⟩ := v.small i a
  obtain ⟨_,lj,rj,_⟩ := v.small j b
  have u : S.sorted (S.rank i)=S.sorted (S.rank j) := by
    rw [sorted,sorted,ri,rj,e]
  rcases lt_trichotomy (S.rank i) (S.rank j) with t|t|t
  · exact False.elim ((v.lt t lj).ne u)
  · exact ri.symm.trans ((congrArg S.order t).trans rj)
  exact False.elim ((v.lt t li).ne u.symm)

theorem morphism (v : S.Valid C) (h : C.table.Valid) (n : ℕ) :
    S.morph C (C.table.state n) :=
  v.big _ (h.inside n)

theorem move (v : S.Valid C) (h : C.table.Valid) (n : ℕ) (w : j<2) :
    key C (2*n+j)=S.step (key C n) j := by
  unfold key
  rw [h.read n w]
  obtain ⟨_,_,a,b⟩ := v.morphism h n
  symm
  interval_cases j <;> assumption

theorem cover (v : S.Valid C) (h : C.table.Valid) (b : i<S.size) :
    ∃ n, key C n=i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases (v.small i b).1 with rfl|⟨l,w,t⟩
    · exact ⟨0,by rw [key,C.table.zero,v.start]⟩
    obtain ⟨n,e⟩ := ih _ l (lt_trans l b)
    exact ⟨2*n+S.digit i,by rw [v.move h _ w,e,t]⟩

theorem residues (v : S.Valid C) (h : C.table.Valid) :
    Fingerprint (listOf C.table.stream) 33 (S.number ∘ key C) (S.out ∘ key C) := by
  constructor
  · intro n
    change S.out (C.project (C.table.state n))=true ↔ _
    rw [(v.morphism h n).2.1]
    exact h.trace.bit n
  intro n
  simp only [Function.comp_apply]
  rw [v.move h n (by decide : 0<2),v.move h n (by decide : 1<2)]
  exact (v.small _ (v.morphism h n).1).2.2.2.2

theorem minimal (v : S.Valid C) (h : C.table.Valid) :
    Lag.Minimal (listOf C.table.stream) 2 S.size := by
  let K (n : ℕ) : Fin S.size := ⟨key C n,(v.morphism h n).1⟩
  apply (v.residues h).optimal K
  · intro i
    obtain ⟨n,t⟩ := v.cover h i.isLt
    exact ⟨n,Fin.ext t⟩
  · intro i j e
    exact congrArg S.out (show key C i=key C j from congrArg Fin.val e)
  · intro i j e r
    have t : key C i=key C j := congrArg Fin.val e
    apply Fin.ext
    change key C _=key C _
    rw [v.move h _ r.isLt,v.move h _ r.isLt,t]
  intro i j e
  exact Fin.ext (v.inj (v.morphism h i).1 (v.morphism h j).1 e)

end Valid
end Compact

end Greedy.DyadicPair
