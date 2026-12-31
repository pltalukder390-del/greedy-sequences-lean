module

public import FollowUp.ThirdsBackwards
public import FollowUp.ThirdsAnomaly

/-!
# An eventual period of three forces the full sequence from the start

The first form has two endpoint units at distance at most four. The
partner has positive endpoints and sum three or four. The same conclusion
holds for every partner of sum at least three if the distance is not three.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open Several

variable {a : ℕ → ℤ} {F G : Form} {z : ℤ} {i : ℕ}

theorem second_later (h : Run F G a) (f : Rule F) (g : Rule G) (head : 0 < G.c 0)
    (big : 3 ≤ G.slope) (bound : G.slope ≤ 4) (alt : 3 ∣ alternating G)
    (pos : 1 ≤ i) (unit : a (i+3) = a (i+2)+1) (good : Good a (i+1)) :
    a i + a (i+3) < G.value a i := by
  have at2 : 2 ≤ a i := by have := h.growth i; omega
  by_cases d : G.d=1
  · have next := h.inc (show i < i+1 by omega)
    have away : 4 ≤ a (i+1) := by have := good.1; omega
    have gap := h.gap_four f g big (i+1)
    rw [show i+1+1=i+2 by omega] at gap
    obtain ⟨u,v⟩ := length_two g big bound head alt d
    rw [Positive.pair d,u,v]
    omega
  have lo := (LocalFactors.endpoints g head h.inc i).1
  have late := h.inc.monotone (show i+2 ≤ i+G.d by have := g.wide; omega)
  have := mul_le_mul_of_nonneg_right (show 2 ≤ G.slope-1 by omega) (h.pos i).le
  omega

theorem no_exception (h : Run F G a) (f : Rule F) (g : Rule G)
    (hf : 0 < F.c 0) (hg : 0 < G.c 0) (s : F.slope=2) (len : F.d=3)
    (big : 3 ≤ G.slope) (bound : G.slope ≤ 4) (p : ∃ b, Tail a b 0) :
    Tail a 1 0 := by
  rcases last_exception p with clean|⟨x,hx,t,bad⟩
  · exact clean
  obtain ⟨rem,u,i,v⟩ := anomaly h f g hf s len big hx t bad
  obtain ⟨pos,unit⟩ := two_apart h f hf s len u v
  have rest := backwards h f hf s len t v
  have alt := t.test h g
  have later := second_later h f g hg big bound alt pos unit (rest (i+1) (by omega))
  rw [end_eval f hf s,len] at v
  have := restore h g (small_head g hg bound alt) t rest (v ▸ later : x < G.value a i)
  omega

theorem period_iff (h : Run F G a) (f : Rule F) (g : Rule G)
    (hf : 0 < F.c 0) (hg : 0 < G.c 0) (s : F.slope=2) (len : F.d ≤ 4)
    (big : 3 ≤ G.slope) (bound : G.slope ≤ 4 ∨ F.d ≠ 3) :
    PeriodThree a ↔ a=seq := by
  constructor
  · intro p
    obtain ⟨degree,t⟩ := normalized_tail h f g big hf s len p
    rcases degree with one|three
    · have eq := vector2 f hf s
      have ones : Positive.Ones F :=
        ⟨one,eq.coeff 0 f.wide,eq.last⟩
      obtain ⟨_,v⟩ := t
      exact h.unique (from_sum f g ones (v.test h g))
    have v := no_exception h f g hf hg s three big (bound.resolve_right (by omega)) t
    apply h.unique
    rw [criterion f g,← set_eq_iff h f g]
    intro x
    by_cases pos : 0 < x
    · rw [v _ (by omega)]
      omega
    refine ⟨?_,by omega⟩
    rintro ⟨j,rfl⟩
    have := h.pos j
    omega
  rintro rfl
  refine ⟨1,?_⟩
  intro x hx
  rw [occurs,occurs]
  omega

theorem period_test (h : Run F G a) (f : Rule F) (g : Rule G)
    (hf : 0 < F.c 0) (hg : 0 < G.c 0) (s : F.slope=2) (len : F.d ≤ 4)
    (big : 3 ≤ G.slope) (bound : G.slope ≤ 4 ∨ F.d ≠ 3) :
    PeriodThree a ↔ Positive.Ones F ∧ 3 ∣ alternating G := by
  rw [period_iff h f g hf hg s len big bound]
  have no : ¬ Positive.Ones G := by
    intro u
    simp [Form.slope,u.1,u.2.1,u.2.2] at big
  have eq : a=seq ↔ Run F G seq := ⟨fun e => e ▸ h,h.unique⟩
  simp [eq,criterion f g,no]

end Greedy.Thirds
