module

public import FollowUp.HarmonicDensity

/-!
# Transferring signed potentials on an arbitrary interval
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Harmonic.EndPoint
open Finset

def segment (f : ℕ → ℤ) (x n : ℕ) := ∑ i ∈ Ioc x n, f i

theorem segment_diff (f : ℕ → ℤ) {x n : ℕ} (le : x ≤ n) :
    segment f x n = zsum f n - zsum f x :=
  eq_sub_of_add_eq' (sum_Ioc_consecutive f (Nat.zero_le _) le)

theorem seg_plus (f g : ℕ → ℤ) (x n : ℕ) :
    segment (fun i => f i + g i) x n = segment f x n + segment g x n :=
  sum_add_distrib

theorem seg_minus (f g : ℕ → ℤ) (x n : ℕ) :
    segment (fun i => f i - g i) x n = segment f x n - segment g x n :=
  sum_sub_distrib f g

theorem seg_const {x n : ℕ} (le : x ≤ n) (c : ℤ) :
    segment (fun _ => c) x n = ((n:ℤ)-x)*c := by
  simp [segment,Nat.card_Ioc,Nat.cast_sub le]

theorem seg_mul (f : ℕ → ℤ) (x n : ℕ) (c : ℤ) :
    segment (fun i => c*f i) x n = c*segment f x n := by
  rw [segment,segment,mul_sum]

variable {a : Stream} {d : Sheet} {b : Margin} {x n k : ℕ}

/-- Sum the exact image values over source indices. The estimate does
not rely on the signs of those values. -/
noncomputable def imageTotal (d : Sheet) (a : Stream) (k N : ℕ) : ℤ :=
  ∑ i ∈ indices a N, d.incoming a k (a.series k i)

theorem end_error (ok : Sound d b) (hf : a.Free) (hk : k = 2 ∨ k = 3) (N : ℕ) :
    |imageTotal d a k N - zsum (d.incoming a k) (k*N)| ≤ ↑(k-1) * b.B := by
  have h (j : ℕ) (no : ¬(a.series k).has j) : d.incoming a k j = 0 := by
    rw [Sheet.incoming,Sheet.receive,ite_eq_right (fun p => no ((zero_clip ok.width).mp p))]
  rw [index_sum _ _ _ h]
  let f := fun i => d.incoming a k (a.series k i)
  let T := indices (a.series k) (k*N)
  let U := indices a N
  have g : imageTotal d a k N - ∑ i ∈ T, f i = ∑ i ∈ U \ T, f i := by
    apply sub_eq_of_eq_add
    exact (sum_sdiff (subset_indices a hk N)).symm
  rw [g]
  calc
    _ ≤ ∑ i ∈ U \ T, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ U \ T, b.B := sum_le_sum fun i _ => incoming_bound ok hf hk _
    _ = ((U \ T).card:ℤ) * b.B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast shortfall a hk N) ok.phiBound

theorem exact_upper (ok : Sound d b) (a : Stream)
    (hk : k = 2 ∨ k = 3) (le : x ≤ n) :
    segment (d.outgoing a k) x n ≤ imageTotal d a k n - imageTotal d a k x := by
  have h (j : ℕ) (no : ¬a.has j) : d.outgoing a k j = 0 := by
    rw [Sheet.outgoing,Sheet.send,ite_eq_right (fun p => no ((zero_clip ok.width).mp p))]
  have sub : indices a x ⊆ indices a n := fun _ e => mem_indices.mpr ((mem_indices.mp e).trans le)
  have eq (f : ℕ → ℤ) :
      ∑ j ∈ indices a n, f j - ∑ j ∈ indices a x, f j =
        ∑ j ∈ indices a n \ indices a x, f j :=
    sub_eq_of_eq_add (sum_sdiff sub).symm
  rw [segment_diff _ le,index_sum _ _ _ h,index_sum _ _ _ h,imageTotal,imageTotal,eq,eq]
  exact sum_le_sum fun i _ => transmitted ok a hk i

theorem transport (ok : Sound d b) (hf : a.Free) (hk : k = 2 ∨ k = 3) (le : x ≤ n) :
    segment (d.outgoing a k) x n ≤
      segment (d.incoming a k) (k*x) (k*n) + 2 * (↑(k-1):ℤ) * b.B := by
  rw [segment_diff _ (Nat.mul_le_mul_left k le)]
  have l := (abs_le.mp (end_error ok hf hk x)).1
  have r := (abs_le.mp (end_error ok hf hk n)).2
  linarith only [l,r,exact_upper ok a hk le]

theorem charge_segment (ok : Sound d b) (hf : a.Free) {X N : ℕ} (le : X ≤ N) :
    segment (d.demand a) X N ≤ segment (d.room a) (2*X) (2*N) + d.w * b.C := by
  let T := (Ioc X N).sigma (fun n => events a n d.w)
  let f : (Σ _ : ℕ, Report) → ℕ × ℕ := fun t => (target t.1 t.2,place t.2)
  let Z := Ioc (2*X) (2*N+d.w) ×ˢ range d.w
  let v : ℕ × ℕ → ℤ := fun t => d.available a t.1 t.2
  have sub : T.image f ⊆ Z := by
    intro x hx
    obtain ⟨⟨n,p⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨l,hp⟩ := mem_sigma.mp h
    obtain ⟨ln,un⟩ := mem_Ioc.mp l
    obtain ⟨_,lt,_,j,_⟩ := mem_reports.mp hp
    change X < n at ln
    change n ≤ N at un
    change p.2 < d.w at lt
    exact mem_product.mpr ⟨mem_Ioc.mpr (show 2*X < 2*n+p.2 ∧ 2*n+p.2 ≤ 2*N+d.w by omega),
      mem_range.mpr j⟩
  have inj : Set.InjOn f T := by
    rintro ⟨n,p⟩ hp ⟨m,q⟩ hq e
    obtain ⟨e₁,e₂⟩ := event_injective (mem_sigma.mp hp).2 (mem_sigma.mp hq).2
      (congrArg Prod.fst e) (congrArg Prod.snd e)
    change n=m at e₁
    change p=q at e₂
    subst m q
    rfl
  calc
    _ = ∑ x ∈ T.image f, v x := by
      rw [sum_image inj]
      unfold T
      rw [sum_sigma]
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro p hp
      exact precise_value hf hp
    _ ≤ ∑ x ∈ Z, v x := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro x hx _
      exact fee_nonneg ok hf _ _ (mem_range.mp (mem_product.mp hx).2)
    _ = segment (d.room a) (2*X) (2*N+d.w) := sum_product _ _ v
    _ ≤ _ := by
      rw [segment_diff _ (by omega : 2*X ≤ 2*N+d.w),segment_diff _ (by omega : 2*X ≤ 2*N)]
      have h := zsum_extend (room_upper ok hf) (2*N) d.w
      omega


end Greedy.Harmonic.EndPoint
