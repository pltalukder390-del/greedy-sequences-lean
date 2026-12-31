module

public import FollowUp.BilateralExistence
public import FollowUp.BilateralBlock

/-!
# Checking the surviving intervals one at a time

The acceptance test below uses integer arithmetic and explicit finite
lists. It is independent of the column arithmetic used to prove that
the list of survivors is complete.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Bilateral

def indices (m : ℕ) : List ℤ := (List.range (2*m)).map fun i : ℕ => (i:ℤ)-m
def central (m : ℕ) (b : ℤ → ℤ) : List ℤ := (indices m).map b
def fromList (m : ℕ) (L : List ℤ) (i : ℤ) : ℤ := L.getD (i+m).toNat 0

variable {d e j m : ℕ} {b c : ℤ → ℤ} {x : ℤ} {L : List ℤ}

theorem index_iff {i : ℤ} : i ∈ indices m ↔ -(m:ℤ) ≤ i ∧ i < m := by
  simp only [indices,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨k,lo,rfl⟩
    omega
  intro h
  exact ⟨(i+m).toNat,by omega,by omega⟩

theorem central_eq : central m b = central m c ↔
    ∀ i : ℤ, -(m:ℤ) ≤ i → i < m → b i=c i := by
  unfold central
  rw [List.map_inj_left]
  simp only [index_iff,and_imp]

theorem central_block (b : ℤ → ℤ) (m : ℕ) :
    central m b = (List.range (2*m)).map (block b m) := by
  rw [central,indices,List.map_map]
  rfl

def hitAt (d e j m : ℕ) (b : ℤ → ℤ) (x : ℤ) : Bool :=
  (indices m).any fun k =>
    decide (k+d < m ∧ leftSum d b k=x) || decide (k+e < m ∧ rightSum e j b k=x)

theorem hitAt_iff : hitAt d e j m b x=true ↔ Hit d e j m m b x := by
  simp only [hitAt,List.any_eq_true,index_iff,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨k,⟨lo,_⟩,h|h⟩
    · exact Or.inl ⟨k,lo,h⟩
    exact Or.inr ⟨k,lo,h⟩
  rintro (⟨k,lo,hi,h⟩|⟨k,lo,hi,h⟩)
  · exact ⟨k,⟨lo,by omega⟩,Or.inl ⟨hi,h⟩⟩
  exact ⟨k,⟨lo,by omega⟩,Or.inr ⟨hi,h⟩⟩

def testInterval (d e j m : ℕ) (b : ℤ → ℤ) : Bool :=
  decide (b (-1)<0 ∧ 0<b 0) &&
  (indices m).all fun i =>
    !(hitAt d e j m b (b i)) &&
    ((indices m).all fun k => decide (i < k → b i < b k)) &&
    (decide (m ≤ i+1) ||
     (decide (b (i+1) ≤ b i+4) &&
       ([1,2,3] : List ℤ).all fun t =>
          decide (b (i+1) ≤ b i+t) || hitAt d e j m b (b i+t)))

theorem test_sound (u : testInterval d e j m b=true) : Slice d e j m m b := by
  simp only [testInterval,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',← Bool.not_eq_true,hitAt_iff,index_iff] at u
  refine ⟨?_,u.1.1,u.1.2,?_,?_⟩
  · intro i k lo lt hi
    exact (u.2 i ⟨lo,by omega⟩).1.2 k ⟨by omega,hi⟩ lt
  · intro i lo hi
    exact (u.2 i ⟨lo,hi⟩).1.1
  intro i lo hi x a z
  obtain ⟨bound,h⟩ := (u.2 i ⟨lo,by omega⟩).2.resolve_left (by omega)
  have l : x-b i ∈ ([1,2,3] : List ℤ) := by simp; omega
  have v := (h _ l).resolve_left (by omega)
  rwa [add_sub_cancel] at v

theorem real (le : j ≤ e) (pos : 0 < m) (fd : d ≤ m) (ge : e ≤ m)
    (ok : testInterval d e j m (fromList m L)=true)
    (eq : central m (fromList m L)=L) : ∃! c, Pattern d e j c ∧ central m c=L := by
  obtain ⟨c,⟨hc,k⟩,unique⟩ := (test_sound ok).realize le pos fd ge
  refine ⟨c,⟨hc,(central_eq.mpr k).trans eq⟩,?_⟩
  exact fun u h => unique u ⟨h.1,central_eq.mp (h.2.trans eq.symm)⟩

end Greedy.Bilateral
