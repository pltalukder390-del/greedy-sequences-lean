module

public import Conjectures.Traps.Verify

/-!
# A short certificate is necessary and sufficient

The certificate stores j+h terms followed by a translation rule. It
checks a finite prefix plus one period of inequalities. No lower bound on
the slope beyond 2 or prior survival check is needed for soundness.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Trap
open Finset

structure Witness where
  terms : List ℤ
  j : ℕ
  h : ℕ
  q : ℤ
  M : ℕ

namespace Witness

def seq (w : Witness) (i : ℕ) : ℤ :=
  if i < w.j then w.terms[i]?.getD 0
  else w.terms[w.j+(i-w.j)%w.h]?.getD 0 + w.q*((i-w.j)/w.h:ℕ)

def check (w : Witness) (F : Form) : Bool :=
  decide (Checks F w.seq w.j w.h w.q w.M)

variable {w : Witness} {F : Form}

theorem law (w : Witness) (hh : 0 < w.h) : Shift w.seq w.j w.h w.q := by
  intro i hi
  rw [seq,seq,ite_eq_right (by omega : ¬ i+w.h < w.j),ite_eq_right (by omega : ¬ i < w.j),
    show i+w.h-w.j = i-w.j+w.h by omega,Nat.add_mod_right,
    Nat.add_div_right _ hh,Nat.cast_add,Nat.cast_one]
  ring

theorem sound (ok : w.check F = true) :
    F.Run w.seq ∧ Shift w.seq w.j w.h w.q ∧ PeriodicGaps w.seq := by
  rw [check,decide_eq_true_eq] at ok
  have s := w.law ok.2.1
  exact ⟨ok.sound s,s,gaps_of_shift ok.2.1 s⟩

def ofTerms (a : ℕ → ℤ) (j h : ℕ) (q : ℤ) (M : ℕ) : Witness :=
  ⟨List.ofFn (fun i : Fin (j+h) => a i.val),j,h,q,M⟩

theorem recover {a : ℕ → ℤ} {j h : ℕ} {q : ℤ} (s : Shift a j h q)
    (hh : 0 < h) (M : ℕ) : (ofTerms a j h q M).seq = a := by
  funext i
  unfold ofTerms seq
  dsimp only
  by_cases hi : i < j
  · rw [ite_eq_left hi,List.getElem?_eq_getElem (by simp; omega)]
    simp
  rw [ite_eq_right hi]
  have hr := Nat.mod_lt (i-j) hh
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [List.getElem_ofFn,Option.getD_some]
  rw [← s.iterate (by omega)]
  congr 1
  have := Nat.mod_add_div (i-j) h
  omega

theorem complete {a : ℕ → ℤ} (run : F.Run a) (hs : 2 ≤ F.slope)
    (per : PeriodicGaps a) : ∃ w : Witness, w.check F = true ∧ w.seq = a := by
  obtain ⟨j,h,q,hh,hq,s⟩ := shift_of_gaps run.inc per
  obtain ⟨i,_,far⟩ := exists_max_image (range (j+h)) (F.value a)
    ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨hg,gaps⟩ := Form.effective_gaps run hs
  let z := (F.cost+1)*((F.d:ℤ)*F.gapBound)
  let M := j+h+(F.value a i).toNat+z.toNat+1
  have ge : j+h ≤ M := by unfold M; omega
  have high : z < M := by unfold M; omega
  have wide : F.value a i < M := by unfold M; omega
  refine ⟨ofTerms a j h q M,?_,recover s hh M⟩
  rw [check,decide_eq_true_eq,recover s hh M]
  change Checks F a j h q M
  refine ⟨hs,hh,hq,ge,run.init,run.first,fun _ _ => run.inc (by omega),?_,?_,?_,
    test_of_shift run hs hh hq s⟩
  · intro k _
    refine ⟨run.accepts k,?_⟩
    intro x hx hx'
    obtain ⟨lo,hi⟩ := mem_Ioo.mp hx
    exact hi.not_ge (run.least k x lo hx')
  · intro n hn
    have := far n (mem_range.mpr hn)
    have := run.growth (M+F.d-1)
    omega
  · intro r _ x hx
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
    have := run.pos (M+r+F.d-1)
    refine Form.trial_high run.inc hs (by omega) ?_ ?_
    · intro v hv
      exact (run.inc.monotone (show M+r+v ≤ M+r+F.d-1 by omega)).trans lo.le
    have width := Form.rise (p := a) (x := M+r) (B := F.gapBound) F.d (fun k _ _ => gaps k)
    have he := mul_le_mul_of_nonneg_left (show x-a (M+r) ≤ F.d*F.gapBound by omega)
      (show 0 ≤ F.cost+1 by have := F.cost_nonneg; omega)
    have := run.growth (M+r)
    unfold z at high
    omega

theorem check_iff (F : Form) (hs : 2 ≤ F.slope) :
    (∃ w : Witness, w.check F = true) ↔ ∃ a, F.Run a ∧ PeriodicGaps a := by
  constructor
  · rintro ⟨w,ok⟩
    exact ⟨_,(sound ok).1,(sound ok).2.2⟩
  rintro ⟨a,h,per⟩
  obtain ⟨w,ok,_⟩ := complete h hs per
  exact ⟨w,ok⟩

end Witness
end Greedy.Trap
