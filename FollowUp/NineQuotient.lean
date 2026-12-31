module

public import FollowUp.NineLower

/-!
# Proving minimality from a surjective quotient and ordered residues
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Ternary
open Finset Several

namespace Small
variable {C : Packed} {S : Small} {p : Spec} {i j n : ℕ}

def key (C : Packed) (n : ℕ) := C.project (C.machine.state n)

namespace Valid

theorem lt (v : S.Valid C) (e : i<j) (l : j<S.size) : S.number i<S.number j := by
  induction j,e using Nat.le_induction with
  | base => exact (v.small i (by omega)).2.2.1 l
  | succ j _ ih => exact lt_trans (ih (by omega)) ((v.small j (by omega)).2.2.1 l)

theorem inj (v : S.Valid C) (a : i<S.size) (b : j<S.size) (e : S.number i=S.number j) :
    i=j := by
  rcases lt_trichotomy i j with t|t|t
  · exact False.elim ((v.lt t b).ne e)
  · exact t
  exact False.elim ((v.lt t a).ne e.symm)

theorem morphism (v : S.Valid C) (h : C.machine.Valid p) (n : ℕ) :
    S.morph C (C.machine.state n) :=
  v.big _ (h.inside n)

theorem move (v : S.Valid C) (h : C.machine.Valid p) (n : ℕ) (w : j<3) :
    key C (3*n+j)=S.step (key C n) j := by
  unfold key
  rw [h.read n w]
  obtain ⟨_,_,a,b,c⟩ := v.morphism h n
  symm
  interval_cases j <;> assumption

theorem residues (v : S.Valid C) (h : C.machine.Valid p) :
    Residues (listOf C.machine.stream) 23 (S.number ∘ key C) (S.out ∘ key C) := by
  constructor
  · intro n
    change S.out (C.project (C.machine.state n))=true ↔ _
    rw [(v.morphism h n).2.1]
    exact h.trace.bit n
  intro n
  simp only [Function.comp_apply]
  rw [v.move h n (by decide : 0<3),v.move h n (by decide : 1<3),v.move h n (by decide : 2<3)]
  exact (v.small _ (v.morphism h n).1).2.2.2

theorem minimal (v : S.Valid C) (h : C.machine.Valid p) :
    Lag.Minimal (listOf C.machine.stream) 3 S.size := by
  let K (n : ℕ) : Fin S.size := ⟨key C n,(v.morphism h n).1⟩
  apply (v.residues h).optimal K
  · intro i
    obtain ⟨l,w,_⟩ := v.small i.val i.isLt
    obtain ⟨n,t⟩ := h.reaches (i:=S.rep i.val) l
    refine ⟨n,Fin.ext ?_⟩
    change C.project (C.machine.state n)=i.val
    rw [t,w]
  · intro i j e
    exact congrArg S.out (show key C i=key C j from congrArg Fin.val e)
  · intro i j e r
    have t : key C i=key C j := congrArg Fin.val e
    apply Fin.ext
    change key C _=key C _
    rw [v.move h _ r.isLt,v.move h _ r.isLt,t]
  intro i j e
  exact Fin.ext (v.inj (v.morphism h i).1 (v.morphism h j).1 e)

theorem optimal (v : S.Valid C) (h : C.machine.Valid p) :
    ∀ a, Run p.first p.second a → Lag.Minimal a 3 S.size := by
  intro a s
  rw [s.unique (h.trace.run h.predictions)]
  exact v.minimal h

end Valid

/-- Each page stores 64 records of 73 bits: a bit, three 12-bit successor
indices, a 23-bit residue and a 13-bit representative in the larger table. -/
def unpack (size : ℕ) (f : ℕ → ℕ) : Small :=
  let atRow (i : ℕ) := f (i/64) >>> (73*(i%64))
  { size
    out := fun i => (atRow i).testBit 0
    step := fun i j => (atRow i >>> (1+12*j))%4096
    rep := fun i => (atRow i >>> 60)%8192
    number := fun i => (atRow i >>> 37)%8388608 }

end Small

end Greedy.Ternary
