module

public import FollowUp.AscentResult
public import Mathlib.Tactic.ClearExcept

/-!
# A sharp search bound for the first large staircase gap (B34)
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {a z b : ℕ → ℕ} {s d h r t v i j k l m n I : ℕ}

/-- The last index of the initial run of consecutive terms. -/
def headLength (s : ℕ) (b : ℕ → ℕ) (h : ℕ) := (s-1)*h + weight s b - 1

/-- Inclusive search limit, with natural subtraction at d = 0. -/
def summit (s : ℕ) (b : ℕ → ℕ) (h d : ℕ) :=
  max (headLength s b h) ((67*d-4)/4)

/-- The least positive gap index above the staircase threshold. -/
def FirstCrossing (s d : ℕ) (a : ℕ → ℕ) (i : ℕ) : Prop :=
  0 < i ∧ critical s d < gap a i ∧ ∀ j, 0 < j → j < i → gap a j ≤ critical s d

/-- Count both colors strictly below an accepted term. -/
theorem Partition.rank_one (p : Partition h a z) (o : a 0 = h) (f : h < z 0)
    (l : z j < a i) (r : a i < z (j+1)) : a i = h+i+(j+1) := by
  have aa (k : ℕ) : h ≤ a k := o ▸ p.inc.monotone (Nat.zero_le k)
  have zz (k : ℕ) := f.trans_le (p.rise.monotone (Nat.zero_le k))
  have cover : Ico h (a i) = (range i).image a ∪ (range (j+1)).image z := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy,lt⟩ := mem_Ico.mp hy
      by_cases hit : Hit z y
      · obtain ⟨u,e⟩ := hit
        exact mem_union_right _ (mem_image.mpr
          ⟨u,mem_range.mpr (p.rise.lt_iff_lt.mp (by omega)),e⟩)
      have good : Hit a y := by
        rcases hy.eq_or_lt with eq|gt
        · exact ⟨0,o.trans eq⟩
        exact (p.full y gt).mpr hit
      obtain ⟨u,e⟩ := good
      exact mem_union_left _ (mem_image.mpr
        ⟨u,mem_range.mpr (p.inc.lt_iff_lt.mp (by omega)),e⟩)
    intro hy
    rcases mem_union.mp hy with m|m
    · obtain ⟨u,g,rfl⟩ := mem_image.mp m
      exact mem_Ico.mpr ⟨aa _,p.inc (mem_range.mp g)⟩
    obtain ⟨u,g,rfl⟩ := mem_image.mp m
    exact mem_Ico.mpr ⟨(zz u).le,(p.rise.monotone (Nat.le_of_lt_succ (mem_range.mp g))).trans_lt l⟩
  have dis : Disjoint ((range i).image a) ((range (j+1)).image z) := by
    apply disjoint_left.mpr
    intro x ax zx
    obtain ⟨u,_,au⟩ := mem_image.mp ax
    obtain ⟨w,_,zw⟩ := mem_image.mp zx
    exact (zz w).not_ge (zw.symm ▸ p.exclusive ⟨u,au⟩ ⟨w,zw⟩)
  have count := congrArg Finset.card cover
  rw [Nat.card_Ico,card_union_of_disjoint dis,card_image_of_injective _ p.inc.injective,
    card_image_of_injective _ p.rise.injective,card_range,card_range] at count
  have := aa i
  omega

theorem Run.head_length (p : Run s d h b a) (o : a 0 = h) (pos : 0 < h)
    (sz : 3 ≤ s) (sr : r < s) (br : b r = d) :
    let L := headLength s b h
    weight s b+(s-2) ≤ L ∧ d < L ∧ holes s b a 0 = h+L+1 ∧ Block a 0 L := by
  obtain ⟨J,lo,eq,bl⟩ := p.first_index o pos
  obtain ⟨t,st,ne,_⟩ := other_min p.size r (visit s b J)
  have := two_weight sr st ne b
  have dj : d < J := by omega
  have first : holes s b a 0 = s*h+weight s b := by
    have l := p.toShape.at_head a 0
    rw [Nat.mul_zero] at l
    rw [l,row]
    have sum : ∑ u ∈ range s, (h+b u) = s*h+weight s b := by
      simp [sum_add_distrib,weight]
    rw [← sum]
    apply sum_congr rfl
    intro x hx
    have val := bl (b x) ((p.bound x (mem_range.mp hx)).trans dj.le)
    simpa [o] using val
  have e : headLength s b h = J := by
    unfold headLength
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left h p.toShape.pos
    omega
  dsimp only
  rw [e]
  exact ⟨lo,dj,eq,bl⟩

/-- Two long intervals between consecutive holes give a central gap,
with its exact rank, length and left neighbour. -/
theorem Partition.indexed_bridge (p : Partition h a z) (o : a 0 = h) (f0 : h < z 0)
    (pos : 0 < m) (lt : l < t) (left : gap z l = m+1) (right : gap z t = m+1)
    (inner : ∀ v, l < v → v < t → gap z v = 1) :
    ∃ j, Isolated a j m ∧ a j = z l+m ∧ a j = h+j+(l+1) ∧
      gap a j = t-l+1 ∧ 2 ≤ gap a (j-m) := by
  have c := f0.trans_le (p.rise.monotone (Nat.zero_le l))
  obtain ⟨k,v,b⟩ := p.swap.between c.le (by omega)
  let j := k+(m-1)
  have f : a j = z l+m := by
    have w := b (m-1) (by omega)
    unfold j
    omega
  have r := gap_add p.rise l
  have wall : Block z (l+1) (t-(l+1)) := by
    apply Block.of_steps p.rise
    intro i e
    exact inner _ (by omega) (by omega)
  have g := p.wall_end (show h ≤ a j by omega) (by omega) wall
    (by rw [Nat.add_sub_of_le (show l+1 ≤ t by omega)]; omega)
  rw [Nat.add_sub_of_le (show l+1 ≤ t by omega)] at g
  have zt := p.rise lt
  have w := p.filled (by omega : h < z t) g.2 right pos
  have rank := p.rank_one o f0 (by omega : z l < a j) (by omega)
  have start := p.inc.lt_iff_lt.mp (show a 0 < a k by omega)
  have cut := p.inc (show k-1 < k by omega)
  have neq : a (k-1) ≠ z l := by
    exact fun e => c.not_ge (p.exclusive ⟨_,e⟩ ⟨l,rfl⟩)
  refine ⟨j,⟨by unfold j; omega,by omega,?_⟩,f,rank,by omega,?_⟩
  · intro i ne hi lo
    rcases lt_or_gt_of_ne ne with e|e
    · exact b.inside (by unfold j at *; omega) (by unfold j at *; omega)
    exact w.2 i e lo
  rw [gap,show j-m=k-1 by unfold j; omega,Nat.sub_add_cancel start]
  omega

theorem Isolated.left_value (w : Isolated a j m) (inc : StrictMono a) (le : i ≤ j)
    (close : j < i+m) : a i + j = a j + i := by
  have bl : Block a i (j-i) := by
    apply Block.of_steps inc
    intro x lt
    exact w.2.2 _ (by omega) (by omega) (by omega)
  have h := bl (j-i) le_rfl
  rw [Nat.add_sub_of_le le] at h
  omega

theorem sum_three_phases {f : ℕ → ℕ} (sr : r < 3) (st : t < 3)
    (sv : v < 3) (tr : t ≠ r) (vr : v ≠ r) (vt : v ≠ t) :
    (∑ i ∈ range 3, f i) = f r + f t + f v := by
  have e : range 3 = ({r,t,v} : Finset ℕ) := by
    ext i
    simp only [mem_range,mem_insert,mem_singleton]
    omega
  rw [e]
  simp [Ne.symm tr,Ne.symm vr,Ne.symm vt,Nat.add_assoc]

theorem Isolated.top_value (w : Isolated a j m) (u : Lead 3 d h b a I r t)
    (sv : v < 3) (vr : v ≠ r) (vt : v ≠ t) (zv : b v = 0)
    (md : d < m) (dj : d ≤ j) :
    holes 3 b a (visit 3 b j r) + 2*d = 3*a j + b t + r := by
  have h0 := u.high
  have ed := u.lower
  have tr := u.other
  have sr := u.top
  have st := u.next
  have ht := w.left_value u.run.inc
    (i := j-d+b t+(if t < r then 1 else 0)) (by split <;> omega) (by omega)
  have hv := w.left_value u.run.inc
    (i := j-d+b v+(if v < r then 1 else 0)) (by split <;> omega) (by omega)
  have moves : (if t < r then 1 else 0) + (if v < r then 1 else 0) = r := by
    split_ifs <;> omega
  rw [visit,h0,u.run.toShape.at_row _ _ sr.le,row,sum_three_phases sr st sv tr vr vt]
  simp only [show (if r < r then 1 else 0) = (0:ℕ) by simp,Nat.add_zero,h0,Nat.sub_add_cancel dj]
  omega

/-- A well separated gap produces a block of consecutive forbidden sums.
Compute the left endpoint index and the length of the resulting block. -/
theorem Isolated.release (w : Isolated a j m) (u : Lead 3 d h b a I r t)
    (sv : v < 3) (vr : v ≠ r) (vt : v ≠ t) (zv : b v = 0)
    (lt : visit 3 b I t < visit 3 b I v) (sz : d+b t+4 ≤ m) (wide : 2*b t+6 ≤ d) :
    ∃ i, 0 < i ∧ critical 3 d < gap a i ∧
      i+3*j+h+2 = 3*a j+d+b t+gap a j ∧
      holes 3 b a (visit 3 b j r+1) = a i+1 ∧
      gap a i = visit 3 b j t - visit 3 b j r + 1 := by
  have big := w.1
  have low : d ≤ j := by omega
  obtain ⟨room,ord,far,_⟩ := u.three_order sv zv lt sz wide low
  have bl : Block (holes 3 b a) (visit 3 b j r+1) (visit 3 b j t-(visit 3 b j r+1)) := by
    apply Block.of_steps u.run.partition.rise
    intro l e
    exact w.unit u sv vr vt low ord far (by omega) (by omega)
  have p := u.run.partition
  have f := u.first
  have above := p.rise.monotone (Nat.zero_le (visit 3 b j r))
  have ge := w.2.1
  have eq := u.run.visit_gap (i:=j) u.top ((u.run.bound r u.top).trans low)
  have et := u.run.visit_gap (i:=j) u.next ((u.run.bound t u.next).trans low)
  obtain ⟨q,start,run⟩ := p.swap.between (i:=visit 3 b j r) (by omega) (by omega)
  let i := q+(gap a j-2)
  have edge : holes 3 b a (visit 3 b j r+1) = a i + 1 := by
    have last := run (gap a j-2) (by omega)
    have := gap_add p.rise (visit 3 b j r)
    unfold i
    omega
  have next := gap_add p.rise (visit 3 b j r)
  have lower : holes 3 b a (visit 3 b j r) < a i := by omega
  have rank := p.rank_one u.origin (by omega) lower (by omega)
  have mid := w.top_value u sv vr vt zv (by omega) low
  have crit := critical_le (d:=d) (by decide : 2 ≤ 3)
  have join := Nat.add_sub_of_le (show visit 3 b j r+1 ≤ visit 3 b j t by omega)
  have wall := p.wall_end (show h ≤ a i by omega) edge bl (by rw [join]; omega)
  have ip := p.inc.lt_iff_lt.mp (show a 0 < a i by rw [u.origin]; omega)
  refine ⟨i,ip,by omega,?_,edge,by omega⟩
  have xt : visit 3 b j r + 3*d = 3*j+r := by rw [visit,u.high]; omega
  omega

/-- Keep the extra divisibility produced by every genuine multiplication step. -/
theorem Lead.final_div (u : Lead s d h b a I r t) :
    ∃ k m, LastTop s b a I r t k m ∧ (k=I ∨ s ∣ m) := by
  have go (n : ℕ) (w : ∃ k m, Climb s b a I r t k m ∧
      (k=I ∨ s ∣ m) ∧ visit s b I t - visit s b k r = n) :
      ∃ k m, LastTop s b a I r t k m ∧ (k=I ∨ s ∣ m) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨k,m,v,div,e⟩ := w
      rcases lt_or_ge (visit s b (k+m) r) (visit s b I t) with l|l
      · have len := v.long u
        have left := v.above u
        have g := visit_strict u.top (b := b) (i := k) (j := k+m)
          (by rw [u.high]; omega) (by omega)
        exact ih (visit s b I t-visit s b (k+m) r) (by omega)
          ⟨_,_,v.step u l,.inr (dvd_mul_right _ _),rfl⟩
      exact ⟨_,_,⟨v,l⟩,div⟩
  exact go _ ⟨_,_,u.root,.inl rfl,rfl⟩

/-- The three-coordinate case in which both early candidates fall short. -/
theorem Climb.third_crossing (w : Climb 3 b a I r t k m)
    (u : Lead 3 d h b a I r t) (div : k=I ∨ 3 ∣ m)
    (cap : m+1 ≤ critical 3 d)
    (rem : visit 3 b I t - visit 3 b k r + 1 ≤ critical 3 d) :
    ∃ i, 0 < i ∧ critical 3 d < gap a i ∧ 4*i+4 ≤ 67*d := by
  have f := w.balance_bound u
  have x := critical_cap (by decide) cap
  have y := critical_cap (by decide) rem
  norm_num at f x y
  have raw : 3*(d+b t)+10 ≤ 3*m := by omega
  have sz : d+b t+4 ≤ m := by omega
  have wide : 2*b t+6 ≤ d := by omega
  obtain ⟨v,sv,vr,vt,zv,l⟩ := u.third
  have above := w.above u
  obtain ⟨ll,g,far,near⟩ := u.three_order sv zv l sz wide above.le
  have crit := critical_le (d:=d) (by decide : 2 ≤ 3)
  have md : 3 ∣ m := by
    rcases div with eq|e
    · subst k; clear * - ll rem; omega
    exact e
  have tight : 2*m ≤ 3*d := by
    clear * - x md
    obtain ⟨a,ha⟩ := md
    omega
  have first := u.first
  clear f x y div md rem cap
  have gt : visit 3 b k r < visit 3 b k t := by omega
  have et := (u.run.visit_gap u.next ((u.run.bound _ u.next).trans above.le)).trans w.value
  have ev := (u.run.visit_gap sv ((u.run.bound _ sv).trans above.le)).trans w.value
  obtain ⟨j,iso,_,rank,dist,_⟩ := u.run.partition.indexed_bridge u.origin (by omega)
    (by omega) g et ev (fun _ e q => w.secondary u sv vr vt gt far near e q)
  obtain ⟨i,ip,over,idx,_,_⟩ := iso.release u sv vr vt zv l sz wide
  refine ⟨i,ip,over,?_⟩
  have start := u.run.start_lower
  rw [u.origin] at start
  have wt := two_weight u.top u.next u.other b
  have sr := u.top
  have st := u.next
  have tr := u.other
  have ht := u.height
  have slope := w.slope
  have base := w.base
  have high := u.high
  have yk : visit 3 b k t + 3*b t = 3*k+t := by clear * - above wide; unfold visit; omega
  have uk : visit 3 b k v = 3*k+v := by simp [visit,zv]
  have topI : visit 3 b I r+3*d = 3*I+r := by clear * - high ht; rw [visit,high]; omega
  have cost : 4*t+2*v ≤ 8+19*b t := by
    clear * - st sv l zv
    unfold visit at l
    by_cases zero : b t = 0
    · rw [zero,zv] at l
      omega
    omega
  have hbound : 2*h+d+b t ≤ I+1 := by clear * - start high wt first; omega
  have elim : i+6*b t ≤ I+9*k+2*t+v+3 := by
    clear * - idx rank yk uk dist hbound g
    omega
  have step : 2*k+I+r+1 = m+3*d := by clear * - slope base topI; omega
  have minI : d+b t+1 ≤ I := by exact ht
  clear * - elim step minI cost tight
  omega

theorem Run.long_head (p : Run s d h b a) (o : a 0 = h)
    (eq : holes s b a 0 = h+I+1) (bl : Block a 0 I)
    (big : critical s d ≤ I+1) : critical s d < gap a I := by
  let T := critical s d
  have hT : d+2 ≤ T := critical_le p.size
  have b0 : Block a 0 (T-1-d+d) := by
    intro j le
    exact bl j (by change T ≤ _ at big; omega)
  have wall := p.expand b0
  rw [Nat.mul_zero] at wall
  have e := bl I le_rfl
  rw [Nat.zero_add,o] at e
  have hit := p.partition.wall (i:=I) (by omega) (by omega) wall
  have inc := amplify_large p.size (show critical s d < T+1 by unfold T; omega)
  unfold amplify at inc
  rw [show T+1-2=T-1 by omega] at inc
  exact inc.trans_le hit

theorem Climb.index_cap (w : Climb s b a I r t k m) (u : Lead s d h b a I r t) :
    k ≤ I+d := by
  have lt := w.early
  by_contra! bad
  have pow := Nat.mul_le_mul_left s (show I-b t+1 ≤ k-b r by have := u.high; omega)
  rw [Nat.mul_succ] at pow
  have st := u.next
  unfold visit at lt
  omega

/-- Either the initial wall or one of the two gaps of the final climb
suffices, except in the three-coordinate case treated above. -/
theorem Run.bounded_search (p : Run s d h b a) (o : a 0 = h)
    (pos : 0 < h) (sz : 3 ≤ s) (sr : r < s) (br : b r = d) :
    ∃ i, 0 < i ∧ critical s d < gap a i ∧ i ≤ summit s b h d ∧
      (4 ≤ s → i ≤ max (headLength s b h) (5*d+1)) := by
  let J := headLength s b h
  obtain ⟨lo,di,eq,bl⟩ := p.head_length o pos sz sr br
  change d < J at di
  change _ ≤ J at lo
  by_cases big : critical s d ≤ J+1
  · exact ⟨J,by omega,p.long_head o eq bl big,le_max_left _ _,fun _ => le_max_left _ _⟩
  have cap := critical_upper p.size d
  obtain ⟨t,st,ne,v⟩ := other_min p.size r (visit s b J)
  have wt := two_weight sr st ne b
  have ht : d+b t+(s-2) ≤ J := by omega
  have small : b t < d := by omega
  have u : Lead s d h b a J r t := ⟨p,sz,o,pos,sr,br,st,ne,v,small,ht,eq,bl⟩
  obtain ⟨k,m,w,div⟩ := u.final_div
  have left := w.1.base
  have up := w.1.index_cap u
  have val := w.1.value
  have pd : 0 < d := by omega
  have narrow : 5*d+1 ≤ summit s b h d := le_max_of_le_right (by omega)
  have done (i : ℕ) (ip : 0 < i) (escape : critical s d < gap a i) (lim : i ≤ 5*d+1) :
      ∃ i, 0 < i ∧ critical s d < gap a i ∧ i ≤ summit s b h d ∧
        (4 ≤ s → i ≤ max (headLength s b h) (5*d+1)) :=
    ⟨i,ip,escape,lim.trans narrow, fun _ => le_max_of_le_right lim⟩
  by_cases first : critical s d < gap a k
  · exact done k (by omega) first (by omega)
  by_cases second : critical s d < gap a (k+m)
  · exact done (k+m) (by omega) second (by omega)
  have wall := w.1.wall u w.2 le_rfl
  have hkm : h ≤ a (k+m) := o ▸ p.inc.monotone (Nat.zero_le _)
  have reach := p.partition.wall hkm (w.1.after u).1 wall
  have early := w.1.early
  have q : m+1 ≤ critical s d := by omega
  have z : visit s b J t-visit s b k r+1 ≤ critical s d := by omega
  rcases eq_or_lt_of_le sz with eq3|more
  · subst s
    obtain ⟨i,ip,g,lim⟩ := w.1.third_crossing u div q z
    exact ⟨i,ip,g,le_max_of_le_right (by omega),by omega⟩
  have f := w.1.balance_bound u
  exact (four_impossible more z q (by omega)).elim

theorem first_crossing_bound (sh : Shape s d b) (attains : ∃ r < s, b r = d)
    (sz : 3 ≤ s) (pos : 0 < h) :
    ∃ i, FirstCrossing s d (fromStart s b h) i ∧ i ≤ summit s b h d ∧
      (4 ≤ s → i ≤ max (headLength s b h) (5*d+1)) := by
  obtain ⟨r,sr,br⟩ := attains
  let a := fromStart s b h
  obtain ⟨i,ip,g,lim,four⟩ := (fromStart_run sh pos).bounded_search rfl pos sz sr br
  have e : ∃ n, 0 < n ∧ critical s d < gap a n := ⟨i,ip,g⟩
  have low := Nat.find_min' e (m:=i) ⟨ip,g⟩
  refine ⟨Nat.find e,⟨(Nat.find_spec e).1,(Nat.find_spec e).2,?_⟩,
    low.trans lim,fun h4 => low.trans (four h4)⟩
  intro j pj lt
  exact le_of_not_gt (fun bad => Nat.find_min e lt ⟨pj,bad⟩)

/-! ## Sharpness on an infinite family -/

/-- Start at one and make the first of the three offsets eight times a power of three. -/
def ridge (n : ℕ) : ℕ → ℕ := fun i => if i = 0 then 8*n else 0

theorem ridge_shape (n : ℕ) : Shape 3 (8*n) (ridge n) :=
  ⟨by decide,fun i _ => by unfold ridge; split <;> omega,⟨1,by decide,rfl⟩⟩

theorem ridge_head (n : ℕ) : headLength 3 (ridge n) 1 = 8*n+1 := by
  simp [headLength,weight,ridge]
  omega

theorem ridge_lead (p : Run 3 (8*n) 1 (ridge n) a) (o : a 0 = 1) (hn : 0 < n) :
    Lead 3 (8*n) 1 (ridge n) a (8*n+1) 0 1 := by
  obtain ⟨_,_,first,bl⟩ := p.head_length o (by decide) (by decide) (r:=0) (by decide) rfl
  rw [ridge_head] at first bl
  refine ⟨p,by decide,o,by decide,by decide,rfl,by decide,by decide,?_,?_,?_,first,bl⟩
  · intro t st ne
    simp [visit,ridge,ne]
    omega
  · change 0 < 8*n
    omega
  · change 8*n+0+1 ≤ 8*n+1
    omega

/-- For u = 3^j the top copy has excess 4u and lies at 6u−3.
Only the positions u = n and u = 3n will be needed below. -/
theorem ridge_climb (u : Lead 3 (8*n) 1 (ridge n) a (8*n+1) 0 1)
    (q : ℕ) (bound : 3^q ≤ 3*n) :
    Climb 3 (ridge n) a (8*n+1) 0 1 (8*n+2*3^q-1) (4*3^q) := by
  induction q with
  | zero =>
    have base := u.root
    have p : visit 3 (ridge n) (8*n+1) 0 + 1 = 4 := by simp [visit,ridge]
    rw [p] at base
    rw [pow_zero,show 8*n+2*1-1=8*n+1 by omega]
    exact base
  | succ q ih =>
    rw [pow_succ] at bound ⊢
    have v := ih (by omega)
    have pos : 0 < 3^q := by positivity
    have e : visit 3 (ridge n) (8*n+2*3^q-1+4*3^q) 0 <
        visit 3 (ridge n) (8*n+1) 1 := by
      simp [visit,ridge]
      omega
    have step := v.step u e
    rw [show 8*n+2*3^q-1+4*3^q = 8*n+2*(3^q*3)-1 by omega,
      show 3*(4*3^q) = 4*(3^q*3) by ring] at step
    exact step

theorem Climb.ridge_value (w : Climb 3 (ridge n) a (8*n+1) 0 1 k m)
    (u : Lead 3 (8*n) 1 (ridge n) a (8*n+1) 0 1) :
    a (k+1) = k+3+3*(k-8*n) ∧ a k+m+1 = a (k+1) := by
  have p := u.run.partition
  have above := w.above u
  have len := w.long u
  have fst := u.first
  have x := w.edge
  have mov := u.run.visit_gap u.top (i:=k) (by rw [u.high]; omega)
  have next := gap_add p.rise (visit 3 (ridge n) k 0)
  have val := w.value
  have rank := p.rank_one u.origin (by omega)
    (show holes 3 (ridge n) a (visit 3 (ridge n) k 0) < a (k+1) by omega) (by omega)
  have := gap_add p.inc k
  simp only [visit, u.high, Nat.add_zero] at rank
  omega

theorem ridge_row (n k : ℕ) (a : ℕ → ℕ) :
    holes 3 (ridge n) a (3*k+1) = a (k+8*n+1) + 2*a k := by
  rw [(ridge_shape n).at_row _ _ (by decide : 1 ≤ 3)]
  simp [row,Finset.sum_range_succ,ridge]
  omega

theorem ridge_right (w : Climb 3 (ridge n) a (8*n+1) 0 1 (14*n-1) (12*n))
    (u : Lead 3 (8*n) 1 (ridge n) a (8*n+1) 0 1) (hn : 0 < n)
    (left : 10*n-1 ≤ k) (right : k ≤ 14*n-1) :
    a (k+8*n+1) = 26*n+k := by
  have v := (w.ridge_value u).1
  let j := 14*n-1+1
  have bl : Block a j (k+8*n+1-j) := by
    apply Block.of_steps u.run.inc
    intro q hq
    exact (w.after u).2 _ (by unfold j; omega) (by unfold j at *; omega)
  have t := bl (k+8*n+1-j) le_rfl
  rw [Nat.add_sub_of_le (by unfold j; omega : j ≤ k+8*n+1)] at t
  unfold j at t
  omega

/-- The two adjacent steps at 3k+1 and 3k+2 carry the same gap. -/
theorem ridge_pair (w : Climb 3 (ridge n) a (8*n+1) 0 1 k m)
    (tail : Climb 3 (ridge n) a (8*n+1) 0 1 (14*n-1) (12*n))
    (u : Lead 3 (8*n) 1 (ridge n) a (8*n+1) 0 1) (hn : 0 < n)
    (left : 10*n-1 ≤ k) (right : k ≤ 14*n-1) :
    ∃ j, Isolated a j m ∧ gap a j = 2 ∧ 2 ≤ gap a (j-m) ∧
      a j = 26*n+k+2*a k+m ∧ a j = 1+j+(3*k+2) := by
  have g1 := u.run.copy k (by decide : 1 < 3)
  have g2 := u.run.copy k (by decide : 2 < 3)
  change gap (holes 3 (ridge n) a) (3*k+1) = gap a k at g1
  rw [w.value] at g1
  change gap (holes 3 (ridge n) a) (3*k+2) = gap a k at g2
  rw [w.value] at g2
  have pos := w.long u
  have first := u.first
  obtain ⟨j,iso,term,rank,dist,start⟩ := u.run.partition.indexed_bridge u.origin
    (by omega) (by omega) (by omega : 3*k+1 < 3*k+2) g1 g2 (by intros; omega)
  rw [ridge_row,ridge_right tail u hn left right] at term
  exact ⟨j,iso,by omega,start,term,rank⟩

/-- Spread of the nonunit steps is measured in hole indices. -/
def Net (z : ℕ → ℕ) (H r : ℕ) :=
  ∀ x, x ≤ r → ∃ y, x ≤ y ∧ y < x+H ∧ 2 ≤ gap z y

theorem Net.first (small : j < m) (tag : 2 ≤ gap z j) : Net z m j :=
  fun _ le => ⟨_,le,by omega,tag⟩

theorem Net.extend (p : Net z m i) (reach : j ≤ i+m) (tag : 2 ≤ gap z j) :
    Net z m j := by
  intro x le
  rcases le_or_gt x i with l|l
  · exact p _ l
  exact ⟨_,le,by omega,tag⟩

theorem Net.before_wall (cov : Net z m l) (p : Partition h a z)
    (o : a 0 = h) (edge : z (l+1) = a i+1) (lt : j < i) :
    gap a j ≤ m+1 := by
  by_contra! big
  have low : h ≤ a j := o ▸ p.inc.monotone (Nat.zero_le j)
  obtain ⟨k,ek,b⟩ := p.between low (by omega)
  have := p.inc lt
  have stop := p.rise.lt_iff_lt.mp (show z k < z (l+1) by omega)
  obtain ⟨y,le,close,tag⟩ := cov k (by omega)
  have := b.inside le (by omega)
  omega

/-- Eleven copies suffice to control every gap preceding the final wall. -/
theorem ridge_net (p : Run 3 (8*n) 1 (ridge n) a) (hn : 0 < n)
    (p0 : 2 ≤ gap a (10*n-1)) (p1 : 2 ≤ gap a (14*n-1))
    (p2 : 2 ≤ gap a (26*n-1)) (p3 : 2 ≤ gap a (30*n-5))
    (p4 : 2 ≤ gap a (34*n-5)) (p5 : 2 ≤ gap a (38*n-5))
    (p6 : 2 ≤ gap a (50*n-5)) :
    Net (holes 3 (ridge n) a) (12*n+1) (visit 3 (ridge n) (50*n-5) 0) := by
  have X (i : ℕ) (le : 8*n ≤ i) (g : 2 ≤ gap a i) :
      2 ≤ gap (holes 3 (ridge n) a) (3*(i-8*n)) := by
    have v := p.copy (i-8*n) (by decide : 0 < 3)
    change gap (holes 3 (ridge n) a) (3*(i-8*n)) = gap a (i-8*n+8*n) at v
    rwa [v,Nat.sub_add_cancel le]
  have Y (i : ℕ) (g : 2 ≤ gap a i) :
      2 ≤ gap (holes 3 (ridge n) a) (3*i+1) := by
    have v := p.copy i (by decide : 1 < 3)
    change gap (holes 3 (ridge n) a) (3*i+1) = gap a i at v
    rwa [v]
  have c0 := Net.first (m:=12*n+1) (by omega) (X _ (by omega) p0)
  have c1 := c0.extend (by omega) (X _ (by omega) p1)
  have c2 := c1.extend (by omega) (Y _ p0)
  have c3 := c2.extend (by omega) (Y _ p1)
  have c4 := c3.extend (by omega) (X _ (by omega) p2)
  have c5 := c4.extend (by omega) (X _ (by omega) p3)
  have c6 := c5.extend (by omega) (X _ (by omega) p4)
  have c7 := c6.extend (by omega) (Y _ p3)
  have c8 := c7.extend (by omega) (Y _ p4)
  have c9 := c8.extend (by omega) (Y _ p5)
  exact c9.extend (j:=3*(50*n-5-8*n)) (by omega) (X _ (by omega) p6)

theorem ridge_witness (u : Lead 3 (8*n) 1 (ridge n) a (8*n+1) 0 1) (hn : 0 < n)
    (pre : Climb 3 (ridge n) a (8*n+1) 0 1 (10*n-1) (4*n))
    (tail : Climb 3 (ridge n) a (8*n+1) 0 1 (14*n-1) (12*n)) :
    FirstCrossing 3 (8*n) a (134*n-1) ∧ gap a (134*n-1) = 24*n+2 := by
  have p := u.run
  have first := pre.value
  have last := tail.value
  have p2 : 2 ≤ gap a (26*n-1) := by
    have h0 := (tail.after u).1
    rw [show 14*n-1+12*n = 26*n-1 by omega] at h0
    have big : 1 ≤ a (26*n-1) := u.origin ▸ p.inc.monotone (Nat.zero_le _)
    exact p.partition.wall (r:=0) big h0 (by intro t ht; simp [show t=0 by omega])
  have prior : 2 ≤ gap a (30*n-5) ∧ 2 ≤ gap a (34*n-5) := by
    obtain ⟨j,_,gj,before,term,rank⟩ := ridge_pair pre tail u hn le_rfl (by omega)
    obtain ⟨e,g⟩ := pre.ridge_value u
    have val : j = 34*n-5 := by omega
    rw [show j-4*n=30*n-5 by omega] at before
    rw [val] at gj
    exact ⟨before,gj.ge⟩
  obtain ⟨j,iso,gj,before,term,rank⟩ := ridge_pair tail tail u hn (by omega) le_rfl
  obtain ⟨e,g⟩ := tail.ridge_value u
  have val : j = 50*n-5 := by omega
  have atj : a j = 92*n-5 := by omega
  have p5 : 2 ≤ gap a (38*n-5) := by rwa [show 38*n-5 = j-12*n by omega]
  have p6 : 2 ≤ gap a (50*n-5) := by rw [← val,gj]
  have net := ridge_net p hn (by omega) (by omega) p2 prior.1 prior.2 p5 p6
  rw [← val] at net
  have ord : visit 3 (ridge n) (8*n+1) 1 < visit 3 (ridge n) (8*n+1) 2 := by
    simp [visit,ridge]
  obtain ⟨i,ip,above,idx,edge,len⟩ := iso.release u (v:=2) (by decide) (by decide)
    (by decide) rfl ord (by change 8*n+0+4 ≤ 12*n; omega)
    (by change 2*0+6 ≤ 8*n; omega)
  change i+3*j+1+2 = 3*a j+8*n+0+gap a j at idx
  have ieq : i = 134*n-1 := by clear * - idx gj atj val hn; omega
  rw [← ieq]
  refine ⟨⟨ip,above,fun q _ hq => ?_⟩,?_⟩
  · have h := net.before_wall p.partition u.origin edge hq
    have eq : critical 3 (8*n) = 12*n+1+1 := by unfold critical; omega
    exact eq ▸ h
  clear * - hn val len
  simp only [visit,ridge,ite_true,show (if 1 = (0:ℕ) then 8*n else 0) = 0 by simp] at len
  omega

/-- Exact equality for every member of an infinite family. -/
theorem first_crossing_sharp (q : ℕ) :
    let n := 3^q
    let a := fromStart 3 (ridge n) 1
    FirstCrossing 3 (8*n) a (134*n-1) ∧
    gap a (134*n-1) = 24*n+2 ∧
    134*n-1 = summit 3 (ridge n) 1 (8*n) ∧
    headLength 3 (ridge n) 1 < 134*n-1 ∧
    4*(134*n-1)+4 = 67*(8*n) := by
  let n := 3^q
  have hn : 0 < n := by unfold n; positivity
  have p := fromStart_run (ridge_shape n) (by decide : 0 < 1)
  have u := ridge_lead p rfl hn
  have pre := ridge_climb u q (show n ≤ 3*n by omega)
  have tail := ridge_climb u (q+1) (by rw [pow_succ]; change n*3 ≤ 3*n; omega)
  change Climb 3 (ridge n) _ _ _ _ (8*n+2*n-1) (4*n) at pre
  rw [show 8*n+2*n-1=10*n-1 by omega] at pre
  rw [pow_succ] at tail
  change Climb 3 (ridge n) _ _ _ _ (8*n+2*(n*3)-1) (4*(n*3)) at tail
  rw [show 8*n+2*(n*3)-1=14*n-1 by omega,show 4*(n*3)=12*n by omega] at tail
  obtain ⟨atPeak,size⟩ := ridge_witness u hn pre tail
  refine ⟨atPeak,size,?_,?_,?_⟩
  · change 134*n-1 = summit 3 (ridge n) 1 (8*n)
    rw [summit,ridge_head]
    omega
  · change headLength 3 (ridge n) 1 < 134*n-1
    rw [ridge_head]
    omega
  change 4*(134*n-1)+4=67*(8*n)
  omega

theorem sharp_offsets_unbounded (B : ℕ) :
    ∃ n, B < 8*n ∧ FirstCrossing 3 (8*n) (fromStart 3 (ridge n) 1) (134*n-1) ∧
      4*(134*n-1)+4 = 67*(8*n) := by
  have above : B < 3^B := by
    induction B with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have v := first_crossing_sharp B
  exact ⟨3^B,by omega,v.1,v.2.2.2.2⟩

/-- If the initial block is already long enough, the first possible
index is the first crossing. This explains the seed-dependent term. -/
theorem first_crossing_initial (sh : Shape s d b) (attains : ∃ r < s, b r = d)
    (sz : 3 ≤ s) (pos : 0 < h) (big : critical s d ≤ headLength s b h+1) :
    FirstCrossing s d (fromStart s b h) (headLength s b h) := by
  obtain ⟨r,sr,br⟩ := attains
  have p := fromStart_run sh pos
  obtain ⟨_,gt,eq,bl⟩ := p.head_length rfl pos sz sr br
  refine ⟨by omega,p.long_head rfl eq bl big,?_⟩
  intro j _ lt
  have := critical_le (d:=d) sh.size
  rw [bl.inside (Nat.zero_le j) (by omega)]
  omega

end Greedy.Stair
