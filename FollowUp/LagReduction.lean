module

public import FollowUp.LagMinimal

/-!
# Finite certificates and transport between digit alphabets
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag
open Finset

def children (t : ℕ) (T : Delta) (f : Frame) : Finset Frame :=
  ((range t).image (T f false)) ∪ ((range t).image (T f true))

def levels (t : ℕ) (T : Delta) : ℕ → Finset Frame
  | 0 => {initial}
  | n+1 => (levels t T n).biUnion (children t T)

instance (t : ℕ) (S : Finset Frame) (T : Delta) : Decidable (Closed t S T) := by
  unfold Closed
  infer_instance

instance (t : ℕ) (S : Finset Frame) (T : Delta) : Decidable (Apart t S T) := by
  unfold Apart
  letI (f g : Frame) : Decidable (signature T t f = signature T t g → f=g) := by
    infer_instance
  letI (f : Frame) : Decidable (∀ g ∈ S, signature T t f = signature T t g → f=g) := by
    infer_instance
  infer_instance

def Cert (t : ℕ) (T : Delta) (S : Finset Frame) (m : ℕ) : Prop :=
  S.card=m ∧ Closed t S T ∧ S ⊆ levels t T 3 ∧ Apart t S T

instance (t : ℕ) (T : Delta) (S : Finset Frame) (m : ℕ) : Decidable (Cert t T S m) := by
  unfold Cert
  infer_instance

structure Similar (t u : ℕ) (T U : Delta) : Prop where
  forth : ∀ j<t, ∃ r<u, ∀ f b, T f b j=U f b r
  back : ∀ r<u, ∃ j<t, ∀ f b, T f b j=U f b r
  first : ∀ f b, T f b 0=U f b 0
  last : ∀ f b, T f b (t-1)=U f b (u-1)

variable {a : ℕ → ℤ} {t u m : ℕ} {K : ℕ → Frame} {T U : Delta} {S : Finset Frame}

theorem Similar.closed (h : Similar t u T U) (c : Closed u S U) : Closed t S T := by
  refine ⟨c.1,?_⟩
  intro f hf b j hj
  obtain ⟨r,lo,g⟩ := h.forth _ (mem_range.mp hj)
  rw [g]
  exact c.2 f hf b r (mem_range.mpr lo)

theorem Similar.apart (h : Similar t u T U) (s : Apart u S U) : Apart t S T := by
  intro f hf g hg eq
  apply s f hf g hg
  simpa only [signature,h.first,h.last] using eq

theorem Similar.access (h : Similar t u T U) (p : System t a K T)
    (k : ℕ) : ∀ f ∈ levels u U k, ∃ n, K n=f := by
  induction k with
  | zero =>
    intro f hf
    rw [levels,mem_singleton] at hf
    exact ⟨0,p.2.1.trans hf.symm⟩
  | succ k ih =>
    intro f hf
    obtain ⟨g,hg,e⟩ := mem_biUnion.mp hf
    obtain ⟨n,rfl⟩ := ih g hg
    have w : ∃ b j, j<u ∧ U (K n) b j=f := by
      rcases mem_union.mp e with l|r
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp l
        exact ⟨false,j,mem_range.mp hj,rfl⟩
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp r
        exact ⟨true,j,mem_range.mp hj,rfl⟩
    obtain ⟨b,j,lj,rfl⟩ := w
    obtain ⟨v,lv,av⟩ := h.back _ lj
    exact ⟨_,(p.2.2.2 n b v lv).trans (av _ b)⟩

theorem Similar.minimal (h : Similar t u T U) (p : System t a K T) (c : Cert u U S m) :
    Minimal a (2*t) m := by
  obtain ⟨rfl,g,v,w⟩ := c
  exact p.exact (h.closed g) (fun f hf => h.access p 3 f (v hf)) (h.apart w)

end Greedy.Lag
