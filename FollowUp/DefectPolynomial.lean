module

public import FollowUp.DefectOverlap

/-!
# A polynomial bound independent of the global common multiple
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Defect
open Finset Several Many Spacing Saturation

def Limits (L : List Form) (C H : ℤ) : Prop :=
  ∀ F ∈ L, F.slope ≤ C ∧ ∃ h : ℕ, Bridge F h ∧ (h:ℤ) ≤ H

def size (C H : ℤ) := max (C*C) ((H+1)*C)

def polynomial (r : ℕ) (C H : ℤ) := (C*((r:ℤ)-1)+1)*size C H

variable {F G : Form} {L : List Form} {M C H : ℤ}

theorem deep_of_limits (p : Positive F) (f : F.slope ≤ C)
    (d : ∃ h : ℕ, Bridge F h ∧ (h:ℤ) ≤ H) : Deep F (size C H) := by
  obtain ⟨h,b,e⟩ := d
  have := p.large
  exact ⟨h,b,(mul_le_mul (by omega : (h:ℤ)+1 ≤ H+1) f (by omega) (by omega)).trans
    (le_max_right _ _)⟩

theorem product_clash (p : Positive F) (q : Positive G)
    (f : F.slope ≤ C) (g : G.slope ≤ C)
    (d : ∃ h : ℕ, Bridge F h ∧ (h:ℤ) ≤ H)
    (e : ∃ h : ℕ, Bridge G h ∧ (h:ℤ) ≤ H)
    {z : ℤ} (u : Class F z) (v : Class G z) : Clash F G (size C H) := by
  have s := p.large
  have t := q.large
  exact clash_of_common (deep_of_limits p f d) (deep_of_limits q g e)
    (mul_pos (by omega : 0 < F.slope) (by omega : 0 < G.slope))
    ((mul_le_mul f g (by omega) (by omega)).trans (le_max_left _ _))
    (dvd_mul_right _ _) (dvd_mul_left _ _) u v

theorem polynomial_bound (c : Critical L M) (b : Limits L C H)
    (miss : ¬Complete L) : Uniform L (polynomial L.length C H) := by
  obtain ⟨F,G,T,z,e,u,v⟩ := conflict_exists c miss
  have f : F ∈ L := e.mem_iff.mpr (by simp)
  have g : G ∈ L := e.mem_iff.mpr (by simp)
  obtain ⟨a,d⟩ := b F f
  obtain ⟨r,t⟩ := b G g
  have h := product_clash (c.rules F f).1 (c.rules G g).1 a r d t u v
  rw [e.length_eq]
  exact perm_uniform (h.critical (perm_critical c e) a r) e

theorem polynomial_iff (c : Critical L M) (b : Limits L C H) :
    Uniform L (polynomial L.length C H) ↔ ¬Complete L := by
  refine ⟨fun h => c.some_bound.mp ⟨_,h⟩,polynomial_bound c b⟩

theorem polynomial_gaps (c : Critical L M) (b : Limits L C H)
    (miss : ¬Complete L) :
    ∃! a, Generates {F | F ∈ L} a ∧
      ∀ i, a (i+1)-a i ≤ polynomial L.length C H := by
  have p := fun F f => (c.rules F f).1
  have r := terms_valid p
  exact ⟨_,⟨r,(polynomial_bound c b miss).gap p r⟩,fun _ t => t.1.unique r⟩

end Greedy.Defect
