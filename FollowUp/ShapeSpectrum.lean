module

public import FollowUp.ShapeExamples

/-!
# The exact spectrum of minimal sizes for each fixed base
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Lag.Below
open Finset

def allowed (s k : ℕ) : Prop :=
  (k=3 ∧ s%2=0) ∨ (k=4 ∧ 3≤s) ∨ (k=5 ∧ 4≤s) ∨ (k=6 ∧ 3≤s) ∨
  (k=7 ∧ 4≤s) ∨ (k=8 ∧ 8≤s) ∨ (k=9 ∧ 6≤s)

instance (s k : ℕ) : Decidable (allowed s k) := by unfold allowed; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem small_cases : ∀ s v d : Fin 8, 0<v.val → v.val<s.val → 0<d.val → d.val<s.val →
    allowed s.val (size (s.val-v.val) v.val d.val) := by decide +kernel

theorem spectrum {s k : ℕ} (lo : 2≤s) : Present s k ↔ allowed s k := by
  constructor
  · rintro ⟨v,d,hv,vs,hd,ds,rfl⟩
    by_cases sm : s<8
    · exact small_cases ⟨s,sm⟩ ⟨v,by omega⟩ ⟨d,by omega⟩ hv vs hd ds
    have hu : 0<s-v := by omega
    have b := below hu hv hd (by omega)
    obtain ⟨a,h,_⟩ := b.1
    have lim := (b.2 a h).2.2
    have three := (three_iff (d:=d) hu hv).mp
    unfold allowed
    by_cases f : size (s-v) v d=3
    · have := three f
      omega
    omega
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
    · exact (present3 lo).mpr h
    · exact present4 h
    · exact present5 h
    · exact present6 h
    · exact present7 h
    · exact present8 h
    · exact present9 h

def Attained (s k : ℕ) := ∃ u v d : ℕ, ∃ hv : 0<v,
  0<u ∧ u+v=s ∧ 0<d ∧ d<s ∧ ∃ a, (form u v d hv).Run a ∧ Minimal a s k

theorem unique_size {s n k : ℕ} {a : ℕ → ℤ} (g : Minimal a s n) (w : Minimal a s k) : n=k := by
  obtain ⟨⟨S,_,D,e,f⟩,u⟩ := g
  obtain ⟨⟨T,_,M,v,z⟩,r⟩ := w
  exact le_antisymm ((u T M z).trans v.le) ((r S D f).trans e.le)

theorem attained_iff {s k : ℕ} (lo : 2≤s) : Attained s k ↔ allowed s k := by
  rw [←spectrum lo]
  constructor
  · rintro ⟨u,v,d,hv,hu,rfl,hd,ds,a,h,w⟩
    refine ⟨v,d,hv,by omega,hd,ds,?_⟩
    rw [show u+v-v=u by omega]
    exact unique_size ((below hu hv hd ds).2 a h).2.1 w
  · rintro ⟨v,d,hv,vs,hd,ds,rfl⟩
    have hu : 0<s-v := by omega
    have b := below hu hv hd (by omega)
    obtain ⟨a,h,_⟩ := b.1
    refine ⟨s-v,v,d,hv,hu,by omega,hd,ds,a,h,?_⟩
    have m := (b.2 a h).2.1
    rwa [show s-v+v=s by omega] at m

end Greedy.Lag.Below
