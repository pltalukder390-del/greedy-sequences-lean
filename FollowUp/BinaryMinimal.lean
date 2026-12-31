module

public import FollowUp.Classes
public import FollowUp.WindowEdges

/-!
# Two short lists of distinguishing binary suffixes

Each possible state is reached. Any two states give different answers
on at least one suffix in the indicated finite list.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary
open Several ShortGaps

def Reads {σ : Type} (D : DFA (Fin 2) σ) (a : ℕ → ℤ) :=
  ∀ ds, ds ∈ D.accepts ↔ Occurs a (readDigits ds)

def Size (a : ℕ → ℤ) (n : ℕ) : Prop :=
  (∃ (σ : Type) (_ : Fintype σ) (D : DFA (Fin 2) σ), Fintype.card σ = n ∧ Reads D a) ∧
  ∀ (σ : Type) [Fintype σ] (D : DFA (Fin 2) σ), Reads D a → n ≤ Fintype.card σ

namespace Machine
variable {Q : Type} (M : Machine Q) {a : ℕ → ℤ}

def dfa : DFA (Fin 2) Q where
  start := M.root
  step i d := if d.val=0 then M.left i else M.right i
  accept := {i | M.output i = true}

theorem eval_number (w : List (Fin 2)) : M.dfa.eval w = M.atNum (readDigits w) := by
  induction w using List.reverseRecOn with
  | nil => exact M.zero.symm
  | append_singleton w r ih =>
    rw [DFA.eval_append_singleton,ih,readDigits_append]
    change (if r.val=0 then _ else _) = _
    rcases (show r.val=0 ∨ r.val=1 by omega) with v|v
    · rw [v,ite_eq_left rfl,Nat.add_zero,M.even]
    rw [v,ite_eq_right (by decide),M.odd]

theorem reads (ok : ∀ n : ℕ, Occurs a n ↔ M.word n = true) : Reads M.dfa a := by
  intro ds
  rw [DFA.mem_accepts,M.eval_number,ok]
  rfl

def code (tests : List (List (Fin 2))) (i : Q) :=
  tests.map (fun w => M.output (M.dfa.evalFrom i w))

abbrev Separates (tests : List (List (Fin 2))) :=
  ∀ i j, M.code tests i = M.code tests j → i = j

theorem eval_concat {σ : Type} (D : DFA (Fin 2) σ) (u v : List (Fin 2)) :
    D.eval (u++v) = D.evalFrom (D.eval u) v :=
  D.evalFrom_of_append _ _ _

theorem minimal [Fintype Q] (ok : ∀ n : ℕ, Occurs a n ↔ M.word n = true)
    (p : Function.Surjective M.atNum) (tests : List (List (Fin 2)))
    (dist : M.Separates tests) : Size a (Fintype.card Q) := by
  refine ⟨⟨Q,inferInstance,M.dfa,rfl,M.reads ok⟩,?_⟩
  intro σ _ D recog
  have cover (i : Q) : ∃ w, M.dfa.eval w = i := by
    obtain ⟨n,e⟩ := p i
    obtain ⟨w,rfl⟩ := readDigits_surjective (by decide : 2 ≤ 2) n
    exact ⟨w,(M.eval_number w).trans e⟩
  choose w hw using cover
  apply Fintype.card_le_of_injective (fun i => D.eval (w i))
  intro i j e
  change D.eval (w i) = D.eval (w j) at e
  apply dist
  unfold code
  apply List.map_congr_left
  intro u _
  have ef : (w i ++ u) ∈ D.accepts ↔ (w j ++ u) ∈ D.accepts := by
    rw [DFA.mem_accepts,DFA.mem_accepts,eval_concat,eval_concat,e]
  rw [recog,recog,← M.reads ok,← M.reads ok,DFA.mem_accepts,DFA.mem_accepts,
    eval_concat,eval_concat,hw,hw] at ef
  exact Bool.eq_iff_iff.mpr ef

end Machine

def ST.tests : List (List (Fin 2)) :=
  [[0],[1,0,1],[1,0],[0,1],[],[1,1,1],[0,0]]

def TU.tests : List (List (Fin 2)) :=
  [[1,1,1,0,0],[1,1,1],[0,1,0,0,1,1],[0,1,1,1,1,0],[0,0,0,0,1,1],[1,0,1,1],
    [0,0],[1,1,1,1,0,0],[1],[0,0,0,0,1],[0,0,0,0,0,1],[1,1,1,1,1,1]]

set_option maxRecDepth 8192 in
theorem ST.distinct : ST.machine.Separates ST.tests := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem TU.distinct : TU.machine.Separates TU.tests := by decide +kernel

theorem ST.exact_size {a : ℕ → ℤ} (h : Process a) : Size a 19 :=
  ST.machine.minimal (ST.correct h) ST.recurrent.access ST.tests ST.distinct

theorem TU.exact_size {a : ℕ → ℤ} (h : Run T U a) : Size a 54 :=
  TU.machine.minimal (TU.correct h) TU.recurrent.access TU.tests TU.distinct

end Greedy.Binary
