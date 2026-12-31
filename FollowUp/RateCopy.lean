module

public import FollowUp.RateAlignment

/-!
# An injection into translated target sites

The source offset within its block is preserved. Splitting the common
parameter by Euclidean division provides the new block index and the
shift u. Given the shift and target site, both inputs can be recovered.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Rates
open Finset Bands

def origin (W N M u j : ℕ) : ℕ := (j*(W*N)+u)/(W*M)

def translate (W N M u g x : ℕ) : ℕ :=
  g*W*origin W N M u (index W x g) + x%(g*W)

def parameter (W M g i v : ℕ) : ℕ := index W i g*(W*M)+v

def encode (W N M g : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  let r := parameter W M g z.1 z.2
  (r%(W*N),g*W*(r/(W*N)) + z.1%(g*W))

def decode (W N M g : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  (translate W N M z.1 g z.2,(index W z.2 g * (W*N) + z.1)%(W*M))

variable {K W g N M i v : ℕ}

theorem encode_index (pw : 0 < W) (pg : 0 < g) (N M i v : ℕ) :
    index W (encode W N M g (i,v)).2 g = parameter W M g i v / (W*N) := by
  have pos := Nat.mul_pos pg pw
  simp only [index,encode]
  rw [Nat.mul_add_div pos,Nat.div_eq_of_lt (Nat.mod_lt _ pos),add_zero]

theorem parameter_index (hv : v < W*M) (g i : ℕ) :
    index W i g = parameter W M g i v / (W*M) := by
  have pos : 0 < W*M := by omega
  rw [parameter,Nat.mul_comm _ (W*M),Nat.mul_add_div pos,Nat.div_eq_of_lt hv,add_zero]

theorem encode_parameter (pw : 0 < W) (pg : 0 < g) (N M i v : ℕ) :
    index W (encode W N M g (i,v)).2 g * (W*N) + (encode W N M g (i,v)).1 =
      parameter W M g i v := by
  rw [encode_index pw pg]
  exact Nat.div_add_mod' _ _

theorem encode_source (pw : 0 < W) (pg : 0 < g) (hv : v < W*M) (N i : ℕ) :
    translate W N M (encode W N M g (i,v)).1 g (encode W N M g (i,v)).2 = i := by
  rw [translate,origin,encode_parameter pw pg,← parameter_index hv]
  have e : (encode W N M g (i,v)).2%(g*W) = i%(g*W) := by
    simp only [encode,Nat.mul_add_mod,Nat.mod_mod]
  rw [e,index,Nat.div_add_mod]

theorem decode_encode (pw : 0 < W) (pg : 0 < g) (hv : v < W*M) (N i : ℕ) :
    decode W N M g (encode W N M g (i,v)) = (i,v) := by
  rw [decode,encode_source pw pg hv,encode_parameter pw pg,parameter,
    Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hv]

def placements (A : Finset ℕ) (K W N M g : ℕ) : Finset (ℕ × ℕ) :=
  ((range (W*N)) ×ˢ arena K M).filter (fun z => translate W N M z.1 g z.2 ∈ A)

theorem placements_lower {A : Finset ℕ} (pw : 0 < W) (pg : 0 < g) (pk : 0 < K)
    (pn : 0 < N) (pm : 0 < M) (bn : 4*K*(g*W) ≤ N) (bm : 4*K*(g*W) ≤ M) :
    (inner A K N).card*(W*M) ≤ (placements A K W N M g).card := by
  rw [← card_range (W*M),← card_product]
  apply card_le_card_of_injOn (encode W N M g)
  · rintro ⟨i,v⟩ h
    obtain ⟨hi,hv⟩ := mem_product.mp h
    obtain ⟨hi,l,r⟩ := mem_inner.mp hi
    have lt := mem_range.mp hv
    have e := in_arena pw pg pk pn pm bn bm l r (parameter_index lt g i)
      (encode_index pw pg N M i v)
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos pw pn)),e⟩,?_⟩
    rw [encode_source pw pg lt]
    exact hi
  rintro ⟨i,v⟩ h ⟨j,t⟩ h' eq
  have hv := mem_range.mp (mem_product.mp h).2
  have ht := mem_range.mp (mem_product.mp h').2
  have e := congrArg (decode W N M g) eq
  rw [decode_encode pw pg hv,decode_encode pw pg ht] at e
  exact e

end Greedy.Rates
