module

public import FollowUp.CenterWindows
public import FollowUp.ThirdsScan

/-!
# A finite necessary condition for any eventual period

Only 2m consecutive terms are used. The centre is shifted once to
compare selected terms and outputs, and six times to cover each hole.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Centers
open Several Thirds

def first (d : ℕ) (w : ℕ → ℤ) (i : ℕ) := w i + w (i+d)
def second (e j : ℕ) (w : ℕ → ℤ) (i : ℕ) := w i + w (i+j) + w (i+e)

structure Possible (m d e j : ℕ) (w : ℕ → ℤ) : Prop where
  up : StrictMono w
  gap : ∀ i, w (i+1) - w i ≤ 4
  low : w (m-1) < 0
  high : 0 < w m
  avoidF : ∀ i k, first d w k ≠ w i
  avoidG : ∀ i k, second e j w k ≠ w i
  cover : ∀ i, i+1 < 2*m → ∀ x : ℤ, w i < x → x < w (i+1) →
    (∃ k, k+d < 2*m ∧ first d w k = x) ∨ (∃ k, k+e < 2*m ∧ second e j w k = x)

variable {a : ℕ → ℤ} {F G : Form} {m d e j : ℕ}

theorem eval_second (g : Rule G) (v : Same G (marks G.d [j])) (hj : j ≤ G.d)
    (a : ℕ → ℤ) (i : ℕ) :
    G.value a i = second G.d j a i := by
  have p := marked_score (L := [j]) g.wide (by simpa) (fun k => a (i+k))
  unfold Form.value
  rw [v.trial]
  simp [score,marks] at p
  unfold Form.trial second
  simp only [marks]
  rw [p]
  ring

theorem test (h : Run F G a) (f : Rule F) (g : Rule G)
    (hf : 0 < F.c 0) (hg : 0 < G.c 0)
    (s : F.slope=2) (t : G.slope=3) (v : Same G (marks G.d [j])) (hj : j ≤ G.d)
    (fd : F.d ≤ m) (ge : G.d ≤ m) (ev : Trap.Eventual (fun n => Occurs a n)) :
    ∃ w, Possible m F.d G.d j w := by
  obtain ⟨b⟩ := exists_frame h f hf s ev (f.wide.trans_le fd)
  have up := b.up h
  refine ⟨b.w,up,?_,b.low,b.high,?_,?_,?_⟩
  · intro i
    have p := h.gap_four f g t.ge (b.u+i)
    unfold Frame.w
    rw [Nat.add_assoc] at p
    omega
  · intro i k
    have := b.disjoint h f i k
    rwa [end_eval f hf s] at this
  · intro i k
    have := b.disjoint h.swap g i k
    rwa [eval_second g v hj] at this
  intro i l x lo hi
  have miss : ¬ Occurs a (x+6*b.c) := by
    convert b.omitted h lo hi 5 using 2
    ring
  have low := (up.monotone (Nat.zero_le i)).trans lo.le
  have high := hi.le.trans (up.monotone (show i+1 ≤ 2*m-1 by omega))
  have pos : 0 < x+6*b.c := by
    have := h.pos (b.u+i)
    have := b.pos
    unfold Frame.w at lo
    omega
  rcases h.cover f g pos miss with u|u
  · have eq : x+6*b.c = x+F.slope*(b.c*((2:ℕ)+1:ℤ)) := by rw [s]; ring
    rw [eq] at u
    obtain ⟨k,lk,hk⟩ := b.inside h f hf fd 2 low high u
    rw [end_eval f hf s] at hk
    exact Or.inl ⟨k,lk,hk⟩
  have eq : x+6*b.c = x+G.slope*(b.c*((1:ℕ)+1:ℤ)) := by rw [t]; ring
  rw [eq] at u
  obtain ⟨k,lk,hk⟩ := b.inside h.swap g hg ge 1 low high u
  rw [eval_second g v hj] at hk
  exact Or.inr ⟨k,lk,hk⟩

theorem grid_test (hd : 0 < d) (he : 0 < e) (hj : j ≤ e)
    (h : Run (marks d []) (marks e [j]) a) (fd : d ≤ m) (ge : e ≤ m)
    (ev : Trap.Eventual (fun n => Occurs a n)) : ∃ w, Possible m d e j w := by
  have z : ∀ i ∈ ([] : List ℕ), i ≤ d := by simp
  have l : ∀ n ∈ [j], n ≤ e := by simpa
  have v : Same (marks e [j]) (marks e [j]) := ⟨rfl,fun _ _ => rfl,rfl⟩
  exact test h (marked_rule hd z) (marked_rule he l) (marked_head ..) (marked_head ..)
    (by simp [marked_slope hd z]) (by simp [marked_slope he l]) v hj fd ge ev

end Greedy.Centers
