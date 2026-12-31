module

public import FollowUp.LagFrame

/-!
# State lower bounds from short suffixes, and a matching upper bound
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

def Reads {b : ℕ} {σ : Type} (M : DFA (Fin b) σ) (a : ℕ → ℤ) :=
  ∀ ds, ds ∈ M.accepts ↔ Occurs a (readDigits ds)

def Minimal (a : ℕ → ℤ) (b m : ℕ) : Prop :=
    (∃ (T : Type) (_ : Fintype T) (D : DFA (Fin b) T), Fintype.card T = m ∧ Reads D a) ∧
    (∀ (T : Type) [Fintype T] (D : DFA (Fin b) T), Reads D a → m ≤ Fintype.card T)

abbrev Delta := Frame → Bool → ℕ → Frame

def signature (T : Delta) (t : ℕ) (f : Frame) :
    Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  let g := T f false 0
  let h := T f true (t-1)
  (f.miss, g.miss, (T f true 0).miss, (T g false 0).miss, (T g true 0).miss,
    (T h false 0).miss, (T h true 0).miss)

def System (t : ℕ) (a : ℕ → ℤ) (K : ℕ → Frame) (T : Delta) : Prop :=
  0<t ∧ K 0 = initial ∧ (∀ n, (K n).miss=false ↔ Occurs a n) ∧
    ∀ n side j, j<t → K (2*t*n+(shift t side+j))=T (K n) side j

def Closed (t : ℕ) (S : Finset Frame) (T : Delta) : Prop :=
  initial ∈ S ∧ ∀ f ∈ S, ∀ side : Bool, ∀ j ∈ range t, T f side j ∈ S

def Apart (t : ℕ) (S : Finset Frame) (T : Delta) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, signature T t f = signature T t g → f=g

variable {a : ℕ → ℤ} {t i j : ℕ} {K : ℕ → Frame} {T : Delta} {S : Finset Frame} {σ : Type}

theorem split (t z : ℕ) (hz : z < 2*t) : ∃ side j, j<t ∧ z=shift t side+j := by
  by_cases g : z<t
  · exact ⟨false,z,g,by simp [shift]⟩
  exact ⟨true,z-t,by omega,by simp only [shift,ite_true]; omega⟩

theorem System.inside (p : System t a K T) (c : Closed t S T) (n : ℕ) : K n ∈ S := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · rw [z,p.2.1]
      exact c.1
    have pt := p.1
    obtain ⟨s,r,l,e⟩ := split t (n%(2*t)) (Nat.mod_lt _ (by omega))
    have u : n/(2*t) < n := Nat.div_lt_self (by omega) (by omega)
    have v := p.2.2.2 (n/(2*t)) s r l
    rw [← e,Nat.div_add_mod] at v
    rw [v]
    exact c.2 _ (ih _ u) s _ (mem_range.mpr l)

theorem System.upper (p : System t a K T) (c : Closed t S T) :
    ∃ D : DFA (Fin (2*t)) S, Reads D a := by
  let F : ℕ → S := fun n => ⟨K n,p.inside c n⟩
  have step (i j : ℕ) (eq : F i=F j) (r : Fin (2*t)) :
      F (2*t*i+r.val) = F (2*t*j+r.val) := by
    obtain ⟨s,v,l,e⟩ := split t r.val r.isLt
    have h : K i=K j := congrArg Subtype.val eq
    apply Subtype.ext
    change K _ = K _
    rw [e,p.2.2.2 _ _ v l,p.2.2.2 _ _ v l,h]
  obtain ⟨rep,D,hr,he,ha⟩ := machine_of_key F (fun n => Occurs a n) step
  refine ⟨D,fun ds => ?_⟩
  rw [DFA.mem_accepts,he,ha,← p.2.2.1,← p.2.2.1]
  have e : K (rep (F (readDigits ds))) = K (readDigits ds) := congrArg Subtype.val (hr _)
  rw [e]

variable {D : DFA (Fin (2*t)) σ}

def Together (D : DFA (Fin (2*t)) σ) (x y : ℕ) : Prop :=
  ∃ u v, readDigits u=x ∧ readDigits v=y ∧ D.eval u = D.eval v

theorem Together.step (h : Together D i j) (s : Bool) (r : ℕ) (b : r<t) :
    Together D (2*t*i+(shift t s+r)) (2*t*j+(shift t s+r)) := by
  obtain ⟨u,v,rfl,rfl,e⟩ := h
  let z : Fin (2*t) := ⟨shift t s+r,by have := shift_le t s; omega⟩
  exact ⟨u++[z],v++[z],readDigits_append _ _,readDigits_append _ _,
    by rw [DFA.eval_append_singleton,DFA.eval_append_singleton,e]⟩

theorem Together.output (h : Together D i j) (p : System t a K T) (v : Reads D a) :
    (K i).miss = (K j).miss := by
  obtain ⟨u,w,rfl,rfl,e⟩ := h
  have : (K (readDigits u)).miss=false ↔ (K (readDigits w)).miss=false := by
    rw [p.2.2.1,p.2.2.1,← v,← v,DFA.mem_accepts,DFA.mem_accepts,e]
  grind

theorem Together.same (h : Together D i j) (p : System t a K T) (v : Reads D a) :
    signature T t (K i)=signature T t (K j) := by
  have l := p.1
  have r : t-1<t := by omega
  have g := h.step false 0 l
  have m := h.step true (t-1) r
  have u := (h.step true 0 l).output p v
  have x := (g.step false 0 l).output p v
  have y := (g.step true 0 l).output p v
  have w := (m.step false 0 l).output p v
  have z := (m.step true 0 l).output p v
  have b := g.output p v
  simp only [p.2.2.2 _ _ _ l,p.2.2.2 _ _ _ r] at b u x y w z
  exact Prod.ext (h.output p v) (Prod.ext b (Prod.ext u (Prod.ext x (Prod.ext y (Prod.ext w z)))))

theorem System.exact (p : System t a K T) (c : Closed t S T)
    (access : ∀ f ∈ S, ∃ n, K n=f) (sep : Apart t S T) : Minimal a (2*t) S.card := by
  obtain ⟨D,hD⟩ := p.upper c
  refine ⟨⟨S,inferInstance,D,Fintype.card_coe S,hD⟩,?_⟩
  intro σ _ M v
  have cover (s : S) : ∃ ds : List (Fin (2*t)), K (readDigits ds) = s.val := by
    obtain ⟨n,h⟩ := access _ s.property
    obtain ⟨ds,rfl⟩ := readDigits_surjective (by have := p.1; omega : 2 ≤ 2*t) n
    exact ⟨ds,h⟩
  choose word hw using cover
  let f (s : S) := M.eval (word s)
  have inj : Function.Injective f := by
    intro i j e
    have meet : Together M (readDigits (word i)) (readDigits (word j)) :=
      ⟨_,_,rfl,rfl,e⟩
    apply Subtype.ext
    apply sep _ i.property _ j.property
    rw [← hw i,← hw j]
    exact meet.same p v
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective f inj

end Greedy.Lag
