module

public import FollowUp.RateLayers

/-!
# Simultaneous availability at the first h multiples

For a given site x choose a ticket in the union of the menus of
x, 2x, ..., hx. The preferred tickets from the interior automatically
belong to every one of these menus. The exceptional mass is counted
once per multiplier.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def index (W x g : ℕ) : ℕ := x / (g*W)

theorem index_scale {k : ℕ} (hk : 0 < k) (W x g : ℕ) :
    index W (k*x) (k*g) = index W x g := by
  rw [index,index,Nat.mul_assoc,Nat.mul_div_mul_left _ _ hk]

def low (L h w : ℕ) : ℕ := w - h*w/L
def high (L h w : ℕ) : ℕ := w + 2*h*w/L

def menu (b : Box) (W x : ℕ) : Finset Label := layer b.F (index W x) b.w

def joint (b : Box) (W x h : ℕ) : Finset Label :=
  (Icc 1 h).biUnion (fun k => menu b W (k*x))

def prefer (b : Box) (W x L h : ℕ) (U : Finset ℕ) : Finset Label :=
  layer (b.I ∩ U) (index W x) (fun g => low L h (b.w g))

variable {b : Box} {K L W x h k g : ℕ}

theorem Smooth.tickets (s : Smooth b K L) (pl : 0 < L) (lim : h ≤ K)
    (hg : g ∈ b.F) (hk : k ∈ Icc 1 h) (hit : k*g ∈ b.F) :
    low L h (b.w g) ≤ b.w (k*g) ∧ b.w (k*g) ≤ high L h (b.w g) := by
  obtain ⟨kp,kl⟩ := mem_Icc.mp hk
  obtain ⟨a,d⟩ := s.close g hg k kp (kl.trans lim) hit
  constructor
  · rw [low,Nat.sub_le_iff_le_add,Nat.add_comm,← Nat.sub_le_iff_le_add,
      Nat.le_div_iff_mul_le pl,Nat.mul_comm _ L, Nat.mul_sub,Nat.sub_le_iff_le_add]
    have := Nat.mul_le_mul_right (b.w g) kl
    omega
  rw [high,Nat.add_comm,← Nat.sub_le_iff_le_add,Nat.le_div_iff_mul_le pl,
    Nat.mul_comm _ L,Nat.mul_sub,Nat.sub_le_iff_le_add]
  have := Nat.mul_le_mul_right (b.w g) (Nat.mul_le_mul_left 2 kl)
  omega

theorem menu_joint (b : Box) (W x : ℕ) (ph : 1 ≤ h) : menu b W x ⊆ joint b W x h := by
  intro t ht
  exact mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,ph⟩,by simpa using ht⟩

theorem Smooth.multiple_ticket (s : Smooth b K L) (pl : 0 < L) (lim : h ≤ K)
    (hg : g ∈ b.I) (hk : k ∈ Icc 1 h) {t : Label}
    (jt : t.1 = index W x g) (wt : t.2 < low L h (b.w g)) :
    t ∈ menu b W (k*x) := by
  have mk := mem_Icc.mp hk
  have hit := s.up g hg k mk.1 (mk.2.trans lim)
  have fit := s.tickets pl lim (s.inner hg) hk hit
  exact mem_layer.mpr ⟨k*g,hit,by rw [index_scale mk.1,jt],lt_of_lt_of_le wt fit.1⟩

theorem Smooth.prefer_joint (s : Smooth b K L) (pl : 0 < L) (ph : 1 ≤ h) (lim : h ≤ K)
    (W x : ℕ) (U : Finset ℕ) : prefer b W x L h U ⊆ joint b W x h := by
  intro t ht
  obtain ⟨g,hg,j,w⟩ := mem_layer.mp ht
  have hk : 1 ∈ Icc 1 h := mem_Icc.mpr ⟨le_rfl,ph⟩
  exact mem_biUnion.mpr ⟨1,hk,s.multiple_ticket pl lim (mem_inter.mp hg).1 hk j w⟩

def excess (b : Box) (W x h : ℕ) : Finset Label :=
  (Icc 1 h).biUnion fun k => layer (b.F \ b.I) (index W (k*x)) b.w

theorem Smooth.joint_subset (s : Smooth b K L) (pl : 0 < L) (lim : h ≤ K) (W x : ℕ) :
    joint b W x h ⊆ layer b.F (index W x) (fun g => high L h (b.w g)) ∪ excess b W x h := by
  intro t ht
  obtain ⟨k,hk,mt⟩ := mem_biUnion.mp ht
  obtain ⟨a,ha,eq,lt⟩ := mem_layer.mp mt
  rw [mem_union]
  by_cases core : a ∈ b.I
  · left
    obtain ⟨kp,kl⟩ := mem_Icc.mp hk
    obtain ⟨g,hg,rfl⟩ := s.down a core k kp (kl.trans lim)
    rw [index_scale kp] at eq
    exact mem_layer.mpr ⟨g,hg,eq,lt_of_lt_of_le lt (s.tickets pl lim hg hk ha).2⟩
  right
  exact mem_biUnion.mpr ⟨k,hk,mem_layer.mpr ⟨a,mem_sdiff.mpr ⟨ha,core⟩,eq,lt⟩⟩

theorem excess_le (b : Box) (W x h : ℕ) : (excess b W x h).card ≤ h*b.bad := by
  unfold excess
  apply le_trans card_biUnion_le
  calc
    _ ≤ ∑ _k ∈ Icc 1 h, b.bad := sum_le_sum (fun _ _ => layer_le _ _ _)
    _ = _ := by simp [Nat.card_Icc]

end Greedy.Rates
