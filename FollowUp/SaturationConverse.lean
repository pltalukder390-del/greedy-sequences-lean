module

public import FollowUp.SaturationGap

/-!
# Exact obstruction to a bound valid for every increasing input
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def initialLine (i : ℕ) : ℤ := (i:ℤ)+1

variable {F : Form} {L : List Form} {x y z M N : ℤ}

theorem line_inc : StrictMono initialLine := by
  intro i j l
  unfold initialLine
  omega

theorem line_value (F : Form) (k : ℕ) :
    F.value initialLine k = offset F + F.slope*((k:ℤ)+1) := by
  apply value_on_run
  intro j _
  unfold initialLine
  omega

theorem line_output (p : Positive F) (l : offset F < z) (h : Class F z) :
    Output F initialLine z := by
  obtain ⟨v,e⟩ := h
  have s := p.large
  have u : 0 < v := by
    by_contra! ne
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ F.slope by omega) ne
    omega
  refine ⟨(v-1).toNat,?_⟩
  rw [line_value,show (((v-1).toNat:ℤ)+1) = v by omega]
  omega

theorem offset_upper (L : List Form) : ∃ B : ℤ, ∀ F ∈ L, offset F < B := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons F L ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨max (offset F+1) B,?_⟩
    intro G g
    rcases List.mem_cons.mp g with rfl|m
    · omega
    have := h G m
    omega

theorem Complete.line (h : Complete L) (p : ∀ F ∈ L, Positive F) :
    ∃ B, ∀ z ≥ B, Marked L initialLine z := by
  obtain ⟨B,b⟩ := offset_upper L
  refine ⟨B,?_⟩
  intro z l
  obtain ⟨F,f,t⟩ := h z
  exact ⟨F,f,line_output (p F f) ((b F f).trans_le l) t⟩

theorem Critical.uniform_iff (c : Critical L M) (b : Spans L M N) :
    Uniform L N ↔ ¬Complete L := by
  refine ⟨?_,c.uniform b⟩
  intro u h
  obtain ⟨x,l⟩ := h.line (fun F f => (c.rules F f).1)
  have := u initialLine line_inc x (x+N) (fun z lo _ => l z lo)
  omega

theorem Critical.some_bound (c : Critical L M) :
    (∃ N, Uniform L N) ↔ ¬Complete L := by
  refine ⟨?_,fun h => ⟨_,c.uniform c.spans h⟩⟩
  rintro ⟨N,u⟩ h
  obtain ⟨x,l⟩ := h.line (fun F f => (c.rules F f).1)
  have := u initialLine line_inc x (x+N) (fun z lo _ => l z lo)
  omega

theorem Critical.finite_test (c : Critical L M) :
    Complete L ↔ ∀ i : ℕ, i < M.toNat → ∃ F ∈ L, Class F i := by
  refine ⟨fun h i _ => h i,?_⟩
  intro u z
  obtain ⟨t,l,h,d⟩ := period_shift c.pos 0 z
  obtain ⟨F,f,v⟩ := u t.toNat (by omega)
  rw [Int.toNat_of_nonneg l] at v
  refine ⟨F,f,?_⟩
  unfold Class
  rw [show z-offset F=(z-t)+(t-offset F) by omega]
  exact dvd_add (dvd_trans (c.rules F f).2 d) v

end Greedy.Saturation
