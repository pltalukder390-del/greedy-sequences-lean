module

public import FollowUp.PairLevels

/-!
# The compulsory initial segment

The two prescribed final entries allow an even index to be reduced to
the preceding odd index by dropping just the last entry.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Pairs
open Finset Extremal
open Thirds (seq)

structure Heart (s : ℕ) (S : Finset ℤ) : Prop where
  pos : 0 < s
  within : Below S (seq s)
  valid : PairFree S
  size : S.card=s+1
  last : Adj S (seq (s-1)) (seq s)

variable {S R : Finset ℤ} {k s m : ℕ} {a b z : ℤ}

theorem Good.heart (p : Good k S) (k1 : 1 ≤ k) :
    Heart (half k) (cut S (seq (half k))) := by
  have h := p.early_pos k1
  have n : 0 < half k := by unfold half;omega
  refine ⟨n,p.within.cut _,free_cut p.valid _,?_,?_⟩
  · rw [← h.2]
    exact enum_at p.within (by rw [p.size];unfold half;omega)
  have v := enum_adj p.within (show half k-1+1 < S.card by rw [p.size];unfold half;omega)
  rw [show half k-1+1=half k by omega,h.1,h.2] at v
  exact adj_cut.mpr ⟨v,le_rfl⟩

theorem lower_cut (p : Below S b) (h : Adj S a b) : cut S a = S.erase b := by
  ext z
  rw [mem_cut,mem_erase]
  constructor
  · have := h.2.2.1
    exact fun t => ⟨by omega,t.1⟩
  rintro ⟨ne,mem⟩
  refine ⟨mem,?_⟩
  by_contra! lt
  exact ne (le_antisymm (mem_Ioc.mp (p mem)).2 (h.2.2.2 z mem lt))

theorem single_cut (p : Below R a) (lt : a < b) : cut (insert b R) a = R := by
  ext z
  rw [mem_cut,mem_insert]
  refine ⟨fun t => t.1.resolve_left (by omega),fun mem => ?_⟩
  exact ⟨Or.inr mem,(mem_Ioc.mp (p mem)).2⟩

theorem free_append (p : Below R a) (v : PairFree R) (lt : a < b)
    (no : b ∉ sums R) : PairFree (insert b R) := by
  apply free_iff.mpr
  intro z hz hit
  obtain ⟨x,y,g,e⟩ := mem_sums.mp hit
  by_cases hi : y ≤ a
  · have t := (adj_cut (x:=a)).mpr ⟨g,hi⟩
    rw [single_cut p lt] at t
    have u := mem_sums.mpr ⟨_,_,t,e⟩
    rcases mem_insert.mp hz with rfl|l
    · exact no u
    exact free_iff.mp v _ l u
  have f := g.2.2.1
  have h : y=b := (mem_insert.mp g.2.1).resolve_right (fun mem => hi (mem_Ioc.mp (p mem)).2)
  have := (mem_Ioc.mp (p ((mem_insert.mp g.1).resolve_left (by omega)))).1
  rcases mem_insert.mp hz with rfl|l
  · omega
  have := mem_Ioc.mp (p l)
  omega

theorem Heart.last_sum (p : Heart s S) : 3*(s:ℤ) ∈ sums S := by
  apply mem_sums.mpr
  refine ⟨_,_,p.last,?_⟩
  have l := p.pos
  have := next_value (s-1)
  rw [show s-1+1=s by omega] at this
  omega

theorem Heart.bound (p : Heart s S) (hit : z ∈ sums S) : z ≤ 3*(s:ℤ) := by
  obtain ⟨x,y,u,rfl⟩ := mem_sums.mp hit
  have t := (mem_Ioc.mp (p.within u.2.1)).2
  have l := p.pos
  have e := next_value (s-1)
  rw [show s-1+1=s by omega] at e
  have v : x ≤ seq (s-1) := by
    by_contra! bad
    have := p.last.2.2.2 x u.1 bad
    have := u.2.2.1
    omega
  omega

theorem odd_end (m : ℕ) :
    seq (2*m)=(stop m:ℤ)-1 ∧ seq (2*m+1)=stop m := by
  unfold seq stop
  omega

theorem even_end (m : ℕ) : seq (2*m+2)=(stop m:ℤ)+2 := by
  unfold seq stop
  omega

theorem Good.odd (p : Good m R) : Heart (2*m+1) R := by
  refine ⟨by omega,?_,p.valid,by rw [p.size],?_⟩
  · rw [(odd_end m).2]
    exact p.within
  rw [Nat.add_sub_cancel,(odd_end m).1,(odd_end m).2]
  exact ⟨p.right_end.1,p.right_end.2,by omega,fun _ _ _ => by omega⟩

theorem Good.even (p : Good m R) : Heart (2*m+2) (insert (seq (2*m+2)) R) := by
  have hb := even_end m
  have hi : (stop m:ℤ) < seq (2*m+2) := by omega
  have n : seq (2*m+2) ∉ R := fun h => hi.not_ge (mem_Ioc.mp (p.within h)).2
  refine ⟨by omega,?_,free_append p.within p.valid hi ?_,?_,?_⟩
  · intro z mem
    apply mem_Ioc.mpr
    rcases mem_insert.mp mem with rfl|h
    · exact ⟨peak_pos _,le_rfl⟩
    have := mem_Ioc.mp (p.within h)
    omega
  · rw [hb,show (stop m:ℤ)+2=(stop m:ℤ)+1+1 by omega]
    exact separated p.value_after
  · rw [card_insert_of_notMem n,p.size]
  rw [show 2*m+2-1=2*m+1 by omega,(odd_end m).2]
  refine ⟨mem_insert_of_mem p.right_end.2,mem_insert_self _ _,hi,?_⟩
  intro z mem lt
  rcases mem_insert.mp mem with rfl|h
  · exact le_rfl
  exact False.elim (lt.not_ge (mem_Ioc.mp (p.within h)).2)

theorem Heart.odd (p : Heart (2*m+1) S) : Good m S :=
  ⟨by rw [← (odd_end m).2];exact p.within,p.valid,by rw [p.size]⟩

theorem Heart.even (p : Heart (2*m+2) S) : Good m (cut S (stop m)) := by
  have g := p.last
  rw [show 2*m+2-1=2*m+1 by omega,(odd_end m).2] at g
  refine ⟨p.within.cut _,free_cut p.valid _,?_⟩
  rw [lower_cut p.within g,card_erase_of_mem g.2.1,p.size]
  omega

end Greedy.Pairs
