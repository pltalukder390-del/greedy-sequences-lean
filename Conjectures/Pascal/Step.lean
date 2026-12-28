module

public import Conjectures.Pascal.Grid

/-!
# Local tests in one tile

The positive horizontal gap equals the first missing position on
the backward ray of step H. The last gap is the unique gap H+1.
-/

@[expose] public section
set_option autoImplicit false

namespace Greedy.Pascal.Grid

structure Step (P : Grid) (x g : ℤ) : Prop where
  pos : 0 < g
  hi : x+g ≤ P.span
  lo : -P.H ≤ x-P.H*g
  right : ∀ t : ℤ, 0 < t → t ≤ g → ((x+t ∈ P.points ∨ x+t = P.span) ↔ t = g)
  back : ∀ t : ℤ, 0 < t → t ≤ g → (x-P.H*t ∈ P.points ↔ t < g)
  last : g = P.H+1 ↔ x+g = P.span

variable {P : Grid} {r k x : ℤ}

theorem extra (hb : P.b = 1) : P.Step 0 1 := by
  have hs := P.span_pos
  have hh := P.H_pos
  have hq := P.Q_ge
  refine ⟨by decide,by omega,by omega,?_,?_,by omega⟩
  · intro t ht ht'
    have hm : 1 ∈ P.points := by
      rw [points_iff]
      exact Or.inr ⟨0,0,top le_rfl (by positivity),by omega,by simp [pos,hb]⟩
    rw [show t = 1 by omega,zero_add]
    exact iff_of_true (Or.inl hm) rfl
  · intro t ht ht'
    rw [show t = 1 by omega,mul_one]
    have hn : 0-P.H ∉ P.points := fun h => by have := points_bounds h; omega
    exact iff_of_false hn (by omega)

theorem interior (h : Tri P.e r k) (hk : 1 ≤ k+P.b) (hu : k < P.Q-1) :
    ∃ g, P.Step (P.pos r k) g := by
  obtain ⟨g,hg,hr,hgk,hrow,hcol⟩ := staircase h hu
  change k+g < P.Q at hgk
  have hx : P.pos r k ∈ P.points := (cell_iff hk (by omega)).mpr (.inl h)
  have hi := (points_bounds hx).2
  have hgap : g ≤ P.H := by unfold H; omega
  have hl : -P.H ≤ P.pos r k - P.H*g := by
    have := mul_le_mul_of_nonneg_left hr P.H_pos.le
    have := P.hb
    unfold pos
    linarith
  refine ⟨g,hg,by omega,hl,?_,?_,by omega⟩
  · intro t ht ht'
    have ht0 : P.pos r k+t ≠ P.span := by omega
    rw [or_iff_left ht0,show P.pos r k+t = P.pos r (k+t) by unfold pos; ring,
      cell_iff (by omega) (by omega),hrow t ht ht']
    have := bounds h
    omega
  · intro t ht ht'
    rw [show P.pos r k - P.H*t = P.pos (r-t) k by unfold pos; ring,
      cell_iff hk (by omega),hcol t ht.le ht']
    omega

/-- The last column has occupied rows 0,...,Q-1 and, only for b=1,
the extra row -1. The next row starts on its diagonal. -/
theorem row_end (hl : 0 ≤ r) (hr : r < P.Q) :
    P.Step (P.pos r (P.Q-1)) (r+1+P.b) := by
  let x := P.pos r (P.Q-1)
  let g := r+1+P.b
  have hb := P.hb
  have hh := P.H_pos
  have hq := P.Q_ge
  have hH : P.H = P.Q+P.b-1 := rfl
  have he : x = (r+1)*P.H+P.b-1 := P.pos_edge _
  have hs : P.span = (P.Q+1)*P.H+P.b := rfl
  have hg : 0 < g := by unfold g; omega
  have hg' : g ≤ P.H+1 := by unfold g; omega
  have hx : x ≤ P.span-P.H-1 := by
    have := mul_le_mul_of_nonneg_right (show r+1 ≤ P.Q by omega) hh.le
    linarith
  have hlow : -P.H ≤ x-P.H*g := by
    unfold g
    rcases (show P.b = 0 ∨ P.b = 1 by omega) with h|h <;> rw [he,h] <;> linarith
  have final : g = P.H+1 ↔ x+g = P.span := by
    constructor
    · intro ht
      have hw : r+1 = P.Q := by unfold g at ht; omega
      rw [he,hw,ht,hs]
      ring
    · omega
  change P.Step x g
  refine ⟨hg,by omega,hlow,?_,?_,final⟩
  · intro t ht ht'
    by_cases hend : r+1 = P.Q
    · have he' : g = P.H+1 := by unfold g; omega
      have hlast := final.mp he'
      have hno : x+t ∉ P.points := fun hm => by have := points_bounds hm; omega
      rw [or_iff_right hno]
      omega
    have hneq : x+t ≠ P.span := by unfold g at *; omega
    rw [or_iff_left hneq]
    have hxy : x+t = P.pos (r+1) (t-P.b) := by
      rw [he,pos]
      ring
    rw [hxy,cell_iff (by omega) (by unfold g at ht'; omega)]
    constructor
    · rintro (h|h)
      · have := bounds h
        unfold g at *
        omega
      · omega
    · intro ht0
      rw [ht0,show g-P.b = r+1 by unfold g; omega]
      exact Or.inl (diagonal (by omega) (show r+1 < P.Q by omega))
  · intro t ht ht'
    have eq : x-P.H*t = P.pos (r-t) (P.Q-1) := by
      rw [he,pos_edge]
      ring
    rw [eq,cell_iff (by omega) (by omega)]
    constructor
    · rintro (h|h)
      · have := bounds h
        unfold g
        omega
      · unfold g; omega
    · intro ht0
      by_cases h0 : 0 ≤ r-t
      · exact Or.inl (edge h0 (show r-t < P.Q by omega))
      · unfold g at *
        exact Or.inr ⟨by omega,by omega,rfl⟩

theorem step (hx : x ∈ P.points) : ∃ g, P.Step x g := by
  rcases points_iff.mp hx with ⟨hb,rfl⟩|⟨r,k,h,hk,rfl⟩
  · exact ⟨1,extra hb⟩
  obtain ⟨hr,hk',hu⟩ := bounds h
  change k < P.Q at hu
  by_cases he : k = P.Q-1
  · subst k
    exact ⟨_,row_end hr (by omega : r < P.Q)⟩
  · exact interior h hk (by omega)

end Greedy.Pascal.Grid
