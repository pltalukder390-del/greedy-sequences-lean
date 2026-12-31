module

public import FollowUp.SwitchLaw

/-!
# Finite local memory for the signed rule
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Mixed

structure Node where
  f : ℤ
  g : ℤ
  wait : List ℤ
  back : List ℤ
  deriving DecidableEq

def Node.need (u : Node) (d : ℕ) : ℤ := 4*(d:ℤ)+3*(u.g-u.f)

def Node.next (u : Node) (d : ℕ) : Node :=
  ⟨u.g,d,((u.need d-d)::u.wait.map (·-(d:ℤ))).filter (0<·),
    0::(u.back.map (·+(d:ℤ))).filter (·≤8)⟩

def Node.Good (u : Node) (d : ℕ) : Prop :=
  (d:ℤ)∉u.wait ∧ u.need d≠d ∧ -u.need d∉u.back

instance (u : Node) (d : ℕ) : Decidable (u.Good d) := by
  unfold Node.Good
  infer_instance

structure At (a : ℕ → ℤ) (i : ℕ) (u : Node) : Prop where
  wide : 2≤i
  older : u.f=a (i-1)-a (i-2)
  recent : u.g=a i-a (i-1)
  waiting : ∀ t : ℤ, t∈u.wait ↔ 0<t ∧ ∃ j, j+3≤i ∧ Q.value a j=a i+t
  behind : ∀ t : ℤ, t∈u.back ↔ 0≤t ∧ t≤8 ∧ ∃ j, j≤i ∧ a j=a i-t
  bound : ∀ k<i, a (k+1)-a k≤5

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ} {i d : ℕ} {u : Node}

theorem At.compute (v : At a i u) (d : ℕ) :
    Q.trial a (i-2) (a i+d)=a i+u.need d := by
  have := v.wide
  rw [qtrial,Node.need,v.older,v.recent,show i-2+1=i-1 by omega]
  ring

theorem At.good (v : At a i u)
    (ok : Allowed Q a (i+1) (a i+d)) : u.Good d := by
  have := v.wide
  obtain ⟨f,s,t⟩ := ok (i-2) (by change i-2+3=i+1; omega)
  rw [v.compute] at s t
  refine ⟨?_,by omega,?_⟩
  · intro p
    obtain ⟨_,j,g,e⟩ := (v.waiting _).mp p
    exact f j (by omega) e
  intro p
  obtain ⟨_,_,j,g,e⟩ := (v.behind _).mp p
  exact t j (by change j<i-2+3; omega) (by omega)

theorem At.legal (v : At a i u) (inc : StrictMono a) (hd : 0<d)
    (lo : -8≤u.need d) (ok : u.Good d) : Allowed Q a (i+1) (a i+d) := by
  have := v.wide
  intro k hk
  change k+3=i+1 at hk
  rw [show k=i-2 by omega,Form.Legal,v.compute]
  refine ⟨?_,by have := ok.2.1; omega,?_⟩
  · intro j hj e
    exact ok.1 ((v.waiting _).mpr ⟨by omega,j,by omega,e⟩)
  intro j hj e
  change j<i-2+3 at hj
  have s := inc.monotone (show j≤i by omega)
  exact ok.2.2 ((v.behind _).mpr ⟨by omega,by omega,j,by omega,by omega⟩)

theorem At.update (v : At a i u) (inc : StrictMono a) (hd : 0<d) (le : d≤5) (e : a (i+1)=a i+d) :
    At a (i+1) (u.next d) := by
  have w := v.wide
  have val : Q.value a (i-2)=a i+u.need d := by
    change Q.trial a (i-2) (a (i-2+3))=_
    rw [show i-2+3=i+1 by omega,e,v.compute]
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · change u.g=_
    rw [v.recent,show i+1-1=i by omega,show i+1-2=i-1 by omega]
  · change (d:ℤ)=_
    rw [show i+1-1=i by omega,e]
    omega
  · intro t
    simp only [Node.next,List.mem_filter,List.mem_cons,List.mem_map,decide_eq_true_eq]
    constructor
    · rintro ⟨rfl|⟨z,hz,rfl⟩,ht⟩
      · exact ⟨ht,i-2,by omega,by omega⟩
      obtain ⟨_,j,lj,ej⟩ := (v.waiting _).mp hz
      exact ⟨ht,j,by omega,by omega⟩
    rintro ⟨ht,j,lj,ej⟩
    refine ⟨?_,ht⟩
    by_cases l : j+3≤i
    · exact Or.inr ⟨t+d,(v.waiting _).mpr ⟨by omega,j,l,by omega⟩,by omega⟩
    rw [show j=i-2 by omega] at ej
    exact Or.inl (by omega)
  · intro t
    simp only [Node.next,List.mem_cons,List.mem_filter,List.mem_map,decide_eq_true_eq]
    constructor
    · rintro (rfl|⟨⟨z,hz,rfl⟩,ht⟩)
      · exact ⟨by omega,by omega,i+1,le_rfl,by omega⟩
      obtain ⟨_,_,j,lj,ej⟩ := (v.behind _).mp hz
      exact ⟨by omega,ht,j,by omega,by omega⟩
    rintro ⟨ht,lt,j,lj,ej⟩
    by_cases l : j≤i
    · have low : 0≤t-d := by
        have := inc.monotone l
        omega
      exact Or.inr ⟨⟨t-d,(v.behind _).mpr ⟨low,by omega,j,l,by omega⟩,by omega⟩,lt⟩
    rw [show j=i+1 by omega] at ej
    exact Or.inl (by omega)
  intro k hk
  by_cases l : k<i
  · exact v.bound k l
  rw [show k=i by omega]
  omega

end Greedy.Switch
