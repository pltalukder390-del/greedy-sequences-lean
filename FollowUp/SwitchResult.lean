module

public import FollowUp.SwitchSync

/-!
# Counterexamples to the base-s conjecture
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Switch
open Finset Several Mixed

variable {L : ℕ} {h : 5≤L} {a : ℕ → ℤ}

theorem not_automatic (r : Run (P L h) Q a) :
    ¬Automatic (10*L) (fun n => Occurs a (n:ℤ)) := by
  classical
  rintro ⟨lb,σ,fs,M,ok⟩
  let : Finite σ := fs
  have words (i : ℕ) (c : Fin 2) :
      ∃ ds : List (Fin (10*L)), (readDigits ds:ℤ)=mark L a i+1+c.val := by
    obtain ⟨ds,eq⟩ := readDigits_surjective lb (mark L a i+1+(c.val:ℤ)).toNat
    refine ⟨ds,?_⟩
    rw [eq]
    unfold mark
    have := b_low r i
    omega
  let key (i : ℕ) (c : Fin 2) : σ := M.eval (words i c).choose
  have collide (i k : ℕ) (e : key i=key k) : height L a i=height L a k := by
    apply Sync.equal r (M:=M) ok
    exact fun c => ⟨_,_,(words i c).choose_spec,(words k c).choose_spec,congrFun e c⟩
  let rep (q : Fin 2 → σ) : ℕ := if p : ∃ i, key i=q then p.choose else 0
  have covered (i : ℕ) : height L a i ∈ Set.range (height L a ∘ rep) := by
    have p : ∃ j, key j=key i := ⟨i,rfl⟩
    refine ⟨key i,?_⟩
    change height L a (rep (key i))=_
    unfold rep
    rw [dite_eq_left p]
    exact collide _ _ p.choose_spec
  let : Fintype (Fin 2 → σ) := Fintype.ofFinite _
  obtain ⟨q,_,hi⟩ := exists_max_image univ (height L a ∘ rep)
    ⟨key 0,mem_univ _⟩
  obtain ⟨i,lo⟩ := unbounded r ((height L a (rep q)).toNat+1)
  obtain ⟨u,hu⟩ := covered i
  have upper : height L a i≤height L a (rep q) := hu ▸ hi u (mem_univ u)
  omega

theorem family (h : 5≤L) :
    Positive (P L h) ∧ (P L h).slope=↑(10*L:ℕ) ∧ Q.slope=1 ∧
    (∃! a, Run (P L h) Q a) ∧
    ∀ a, Run (P L h) Q a →
    (∀ k, a (k+1)-a k≤5) ∧ (∃ j, a (j+1)-a j=5) ∧
    ¬Automatic (10*L) (fun n => Occurs a (n:ℤ)) := by
  exact ⟨ppos h,by simpa using (sums h).1,(sums h).2,exists_unique h,
    fun _ r => ⟨gaps r,(sharp_gap r).2,not_automatic r⟩⟩

/-- Conjecture 7.9, with the endpoint conditions from Definition 1.2. -/
def Conjecture79 : Prop :=
  ∀ (F G : Form) (s : ℕ) (a : ℕ → ℤ), Positive F → F.slope=s → 2≤s →
    0<G.d → G.c 0≠0 → G.slope=1 → Run F G a →
    (∃ C : ℤ, ∀ i, a (i+1)-a i≤C) → Automatic s (fun n => Occurs a (n:ℤ))

theorem refute : ¬Conjecture79 := by
  intro claim
  obtain ⟨fp,s,t,⟨a,r,_⟩,out⟩ := family (L:=5) (by decide)
  have u := out a r
  exact u.2.2 (claim _ Q 50 a fp s (by decide) (by decide) (by decide) t r ⟨5,u.1⟩)

end Greedy.Switch
