import WeightedHilbert.RatePacketProfiles
import WeightedHilbert.Progression

/-! Occupied intervals and nearest-site radii for the product construction in Section 11.3. -/
noncomputable section
open Set MeasureTheory Metric
namespace WeightedHilbert.Rate
namespace Packet
variable {I : Type} [Fintype I] [DecidableEq I]
variable {n k : ℕ} {C ε : ℝ} {t r : I → ℝ}

lemma r_pos (hp : Placed k C ε t r) (i : I) : 0 < r i :=
  zero_lt_one.trans_le (hp.scale i).1

lemma len_pos (hp : Placed k C ε t r) (n : ℕ) (i : I) : 0 < len r n i :=
  mul_pos (by positivity) (r_pos hp i)

lemma half_le (hp : Placed k C ε t r) (hn : n ≤ 43) (i : I) : len r n i / 2 ≤ 22 * r i := by
  have h : (n:ℝ) ≤ 43 := by exact_mod_cast hn
  unfold len
  nlinarith only [mul_le_mul_of_nonneg_right h (r_pos hp i).le]

omit [Fintype I] [DecidableEq I] in
lemma region_iff (t r : I → ℝ) (n : ℕ) (i : I) (z : ℝ) :
    z ∈ region t r n i ↔ |z - t i| < len r n i / 2 := by
  rw [region, mem_Ioo, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

lemma region_eq (hp : Placed k C ε t r) (hn : 0 < n) (i : I) (z : ℝ) :
    z ∈ region t r n i ↔ ∃ j, |z-sites t r n (i,j)| < r i := by
  let y := (z-t i)/r i + ((n:ℝ)+1)/2
  have hr := r_pos hp i
  have h₀ : z ∈ region t r n i ↔ y ∈ Ioo 0 ((n:ℝ)+1) := by
    rw [region,len,mem_Ioo,mem_Ioo]
    unfold y
    rw [← neg_lt_iff_pos_add,lt_sub_iff_add_lt'.symm]
    field_simp
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [h₀,← occupied_grid hn]
  apply exists_congr
  intro j
  have he : z-sites t r n (i,j) = (y-grid n j)*r i := by
    unfold sites mid y
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos hr]
  simpa only [one_mul] using (mul_lt_mul_iff_left₀ hr (b := |y-grid n j|) (c := 1)).symm

lemma occupied_eq (hp : Placed k C ε t r) (hn : 0 < n) :
    occupied (sites t r n) (radii r n) = ⋃ i, region t r n i := by
  ext z
  simp only [occupied,mem_setOf_eq,mem_iUnion,region_eq hp hn,Prod.exists,radii]

lemma site_mem (hp : Placed k C ε t r) (i : I × Fin n) : sites t r n i ∈ region t r n i.1 := by
  rw [region_iff,sites,add_sub_cancel_left,len,mid,abs_lt]
  exact ⟨by nlinarith [mul_pos (r_pos hp i.1) (grid_bounds i.2).1],
    by nlinarith [mul_lt_mul_of_pos_left (grid_bounds i.2).2 (r_pos hp i.1)]⟩

lemma separated (hp : Placed k C ε t r) {i j : I} (hij : i ≠ j) :
    1000*r i ≤ |t i-t j| ∧ 1000*r j ≤ |t i-t j| := by
  have h := hp.sep i j hij
  constructor <;> apply le_trans _ h
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

lemma disjoint (hp : Placed k C ε t r) (hn : n ≤ 43) :
    Pairwise (Function.onFun Disjoint (region t r n)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro z hi hj
  have h₁ := ((region_iff _ _ _ _ _).mp hi).trans_le (half_le hp hn i)
  have h₂ := ((region_iff _ _ _ _ _).mp hj).trans_le (half_le hp hn j)
  have h₃ := abs_sub_le (t i) z (t j)
  rw [abs_sub_comm (t i) z] at h₃
  obtain ⟨h₄,h₅⟩ := separated hp hij
  linarith [r_pos hp i,r_pos hp j]

lemma admissible (hp : Placed k C ε t r) (hn : n ≤ 43) (hn' : 0 < n) :
    Admissible (sites t r n) (radii r n) := by
  refine ⟨fun i => r_pos hp i.1, ?_⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  by_cases he : i = i'
  · subst i'
    have hne : j ≠ j' := by intro h₀; subst j'; exact h rfl
    simp only [sites,radii,mid,add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_cancel_right,
      abs_mul,abs_of_pos (r_pos hp i)]
    exact le_mul_of_one_le_right (r_pos hp i).le ((grid_admissible n).sep j j' hne)
  · rw [abs_sub_comm]
    apply le_of_not_gt
    intro hlt
    exact Set.disjoint_left.mp (disjoint hp hn he) ((region_eq hp hn' i _).mpr ⟨j,hlt⟩)
      (site_mem hp (i',j'))

lemma span (hp : Placed k C ε t r) (hn : n ≤ 43) (hn' : 0 < n) :
    spanLength (sites t r n) (radii r n) = ∑ i,len r n i := by
  rw [spanLength,occupied_eq hp hn',measureReal_iUnion_fintype (disjoint hp hn)
    (fun _ => measurableSet_Ioo) (fun _ => measure_Ioo_lt_top.ne)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [region,Real.volume_real_Ioo,
    show t i+len r n i/2-(t i-len r n i/2) = len r n i by ring,
    max_eq_left (len_pos hp n i).le]

lemma region_bound (hp : Placed k C ε t r) (hn : n ≤ 43) (hw : 100*R k ≤ width k)
    {i : I} {z : ℝ} (hz : z ∈ region t r n i) : |z| ≤ width k / 2 := by
  have h₁ := ((region_iff _ _ _ _ _).mp hz).trans_le (half_le hp hn i)
  have h₂ := abs_sub_le z (t i) 0
  simp only [sub_zero] at h₂
  linarith [hp.center i, (hp.scale i).2, R_pos k]

lemma support (hp : Placed k C ε t r) (hn : n ≤ 43) (hn' : 0 < n)
    (hw : 100*R k ≤ width k) :
    occupied (sites t r n) (radii r n) ⊆ closedBall 0 (width k) := by
  rw [occupied_eq hp hn']
  refine iUnion_subset fun i z hz => ?_
  rw [mem_closedBall,Real.dist_eq,sub_zero]
  exact (region_bound hp hn hw hz).trans (half_le_self (width_pos k).le)

end Packet
end WeightedHilbert.Rate
