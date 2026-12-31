module

public import FollowUp.ShapeSlots

/-!
# A finite record of one output and at most five marks
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

structure Code where
  root : Bool
  miss : Bool
  prev : Bool
  clean : Bool
  middle : Bool
  next : Bool
  last : Bool
  deriving DecidableEq, Repr

noncomputable def yes (P : Prop) : Bool := by classical exact decide P

@[simp] theorem yes_true {P : Prop} : yes P=true ↔ P := by classical simp [yes]
@[simp] theorem yes_false {P : Prop} : yes P=false ↔ ¬ P := by classical simp [yes]
@[simp] theorem yes_eq {P Q : Prop} : yes P=yes Q ↔ (P ↔ Q) := by
  constructor
  · intro h
    rw [← yes_true (P:=P),← yes_true (P:=Q),h]
  exact fun h => congrArg yes (propext h)

def origin : Code := ⟨true,true,false,false,false,false,false⟩
def merged : Code := ⟨false,true,true,false,false,false,false⟩

noncomputable def raw (p : Shape) (a : ℕ → ℤ) (n : ℤ) : Code :=
  let x := n-p.A
  ⟨false,yes (Hole a n),
    yes (p.gateP ∧ Shifted p a (x-1)),yes (Clear p a x),
    yes (p.gateM ∧ Shifted p a x),yes (p.gateQ ∧ Clear p a (x+1)),
    yes (p.gateN ∧ Shifted p a (x+1))⟩

noncomputable def start (p : Shape) := if yes p.shared then merged else origin

noncomputable def state (p : Shape) (a : ℕ → ℤ) (n : ℤ) : Code :=
  if n=0 then start p else raw p a n

def Same (a : ℕ → ℤ) (x y l r : ℤ) :=
  ∀ i : ℤ, l≤i → i<r → (Hole a (x+i) ↔ Hole a (y+i))

def Alike (p : Shape) (a : ℕ → ℤ) (n m : ℤ) :=
  Same a (p.s*n) (p.s*m) (-p.A) (p.s+p.B)

variable {p : Shape} {a : ℕ → ℤ} {n m : ℤ}

theorem Realizes.output (h : Realizes p a) (n : ℤ) :
    (state p a n).miss=false ↔ Occurs a n := by
  by_cases e : n=0
  · have f : ¬ Occurs a 0 := h.zero
    simp only [state,ite_eq_left e,start]
    split <;> simp [merged,origin,e,f]
  simp [state,e,raw,Hole]

theorem Shape.read_at (p : Shape) (a : ℕ → ℤ) (x : ℤ) :
    (Pattern p a x p.L ↔ Shifted p a (x-1)) ∧
    (Pattern p a x p.W ↔ Clear p a x) ∧
    (Pattern p a x (p.L+p.s) ↔ Shifted p a x) ∧
    (Pattern p a x (p.W+p.s) ↔ Clear p a (x+1)) ∧
    (Pattern p a x (p.L+2*p.s) ↔ Shifted p a (x+1)) := by
  have := p.locations
  have := p.base
  unfold Pattern
  grind

theorem Realizes.read (h : Realizes p a) (pn : 0<n) (pm : 0<m)
    (same : Alike p a n m) (z : ℤ) (hz : p.within z) :
    Pattern p a (n-p.A) z ↔ Pattern p a (m-p.A) z := by
  rw [← h.exact pn hz,← h.exact pm hz]
  exact same _ hz.1 hz.2

theorem Realizes.encode (h : Realizes p a) (pn : 0<n) (pm : 0<m)
    (e : Hole a n ↔ Hole a m) (same : Alike p a n m) : raw p a n = raw p a m := by
  obtain ⟨l,c,r,q,v⟩ := p.slots
  have f := h.read pn pm same
  have w (z : ℤ) := p.read_at a z
  simp only [raw,Code.mk.injEq,yes_eq,true_and]
  refine ⟨e,and_congr_right (fun u => ?_),?_,and_congr_right (fun u => ?_),
    and_congr_right (fun u => ?_),and_congr_right (fun u => ?_)⟩
  · simpa only [(w _).1] using f _ (l.mpr u)
  · simpa only [(w _).2.1] using f _ c
  · simpa only [(w _).2.2.1] using f _ (r.mpr u)
  · simpa only [(w _).2.2.2.1] using f _ (q.mpr u)
  · simpa only [(w _).2.2.2.2] using f _ (v.mpr u)

theorem Realizes.decode (h : Realizes p a) (pn : 0<n) (pm : 0<m)
    (e : raw p a n = raw p a m) : (Hole a n ↔ Hole a m) ∧ Alike p a n m := by
  simp only [raw,Code.mk.injEq,yes_eq,true_and] at e
  refine ⟨e.1,?_⟩
  intro i l r
  have u : p.within i := ⟨l,r⟩
  rw [h.exact pn u,h.exact pm u]
  obtain ⟨_,f,g,j,k,t⟩ := e
  obtain ⟨x,_,y,z,w⟩ := p.slots
  unfold Pattern
  refine or_congr (and_congr_right fun h => ?_) (or_congr (and_congr_right fun _ => g)
    (or_congr (and_congr_right fun h => ?_) (or_congr (and_congr_right fun h => ?_)
      (and_congr_right fun h => ?_))))
  · have v := x.mp (h ▸ u)
    exact ⟨fun s => (f.mp ⟨v,s⟩).2,fun s => (f.mpr ⟨v,s⟩).2⟩
  · have v := y.mp (h ▸ u)
    exact ⟨fun s => (j.mp ⟨v,s⟩).2,fun s => (j.mpr ⟨v,s⟩).2⟩
  · have v := z.mp (h ▸ u)
    exact ⟨fun s => (k.mp ⟨v,s⟩).2,fun s => (k.mpr ⟨v,s⟩).2⟩
  · have v := w.mp (h ▸ u)
    exact ⟨fun s => (t.mp ⟨v,s⟩).2,fun s => (t.mpr ⟨v,s⟩).2⟩

end Greedy.Lag.Below
