import WeightedHilbert.RatePacketGeometry

/-!
# Subtracting the other occupied intervals

For a point in block B the complement of its own interval consists of
the full exterior together with all intervals belonging to other copies.
The latter integrals are exactly the charges in the product formula.
-/
noncomputable section
open Set MeasureTheory Metric
namespace WeightedHilbert.Rate
namespace Packet
variable {I : Type} [Fintype I] [DecidableEq I]
variable {n k : ℕ} {C ε : ℝ} {t r : I → ℝ}

lemma apart (hp : Placed k C ε t r) (hn : n ≤ 43)
    (i : I × Fin n) {A : I} (ha : A ≠ i.1) :
    let d := |t i.1 - t A|
    0 < d ∧ 3*d/4 ≤ |sites t r n i - t A| ∧ len r n A / 2 ≤ d / 4 := by
  obtain ⟨h₁,h₂⟩ := separated hp ha.symm
  have ht := ((region_iff _ _ _ _ _).mp (site_mem hp i)).trans_le (half_le hp hn i.1)
  rw [abs_sub_comm] at ht
  have h := abs_sub_le (t i.1) (sites t r n i) (t A)
  dsimp
  exact ⟨by linarith [r_pos hp i.1],by linarith [r_pos hp i.1],
    by linarith [half_le hp hn A,r_pos hp A]⟩

lemma charge_bounds (hp : Placed k C ε t r) (hn : n ≤ 43)
    (i : I × Fin n) {A : I} (ha : A ≠ i.1) :
    0 ≤ charge t r n A (sites t r n i) ∧
      r i.1 * charge t r n A (sites t r n i) ≤ r A / |t i.1-t A| := by
  obtain ⟨hd,h₁,h₂⟩ := apart hp hn i ha
  have hl := len_pos hp n A
  have he : |t i.1-t A|^2 / 2 ≤
      (sites t r n i-t A)^2 - (len r n A/2)^2 := by
    have he₁ := pow_le_pow_left₀ (by positivity) h₁ 2
    have he₂ := pow_le_pow_left₀ (by positivity) h₂ 2
    rw [sq_abs] at he₁
    linarith only [he₁,he₂]
  have hden := lt_of_lt_of_le (by positivity) he
  unfold charge
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_div_iff₀ hden hd]
  have hm := (separated hp ha.symm).1
  have ht := half_le hp hn A
  have ha' := r_pos hp A
  have hr := r_pos hp i.1
  calc
    _ ≤ r i.1 * (44*r A) * |t i.1-t A| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hr.le) hd.le
    _ ≤ r A * (|t i.1-t A|^2/2) := by
      linarith only [mul_le_mul_of_nonneg_right (show 88*r i.1 ≤ |t i.1-t A| by linarith)
        (show 0 ≤ r A * |t i.1-t A| by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left he ha'.le

lemma charge_sum (hp : Placed k C ε t r) (hn : n ≤ 43) (i : I × Fin n) :
    0 ≤ ∑ A ∈ Finset.univ.erase i.1, charge t r n A (sites t r n i) ∧
    r i.1 * (∑ A ∈ Finset.univ.erase i.1, charge t r n A (sites t r n i)) ≤ ε := by
  refine ⟨Finset.sum_nonneg fun A ha =>
    (charge_bounds hp hn i (Finset.mem_erase.mp ha).1).1, ?_⟩
  rw [Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum fun A ha =>
    (charge_bounds hp hn i (Finset.mem_erase.mp ha).1).2) (hp.small i.1)

lemma remote_pole (hp : Placed k C ε t r) (hn : n ≤ 43)
    (i : I × Fin n) {A : I} (ha : A ≠ i.1) (m : I × Fin n → ℝ) :
    (∫ z in region t r n A, pole (sites t r n) m i z) =
      m i * charge t r n A (sites t r n i) := by
  let x := sites t r n i
  let b := len r n A / 2
  let y := t A
  obtain ⟨hd,h₁,h₂⟩ := apart hp hn i ha
  have hb : 0 < b := half_pos (len_pos hp n A)
  have hxy : b < |x-y| := by unfold b x y; linarith
  have hlt : y-b < y+b := by linarith
  have hne (w : ℝ) (hw : w ∈ Icc (y-b) (y+b)) : w-x ≠ 0 := by
    intro he
    apply hxy.not_ge
    rw [abs_le]
    constructor <;> linarith [hw.1,hw.2]
  have der (z : ℝ) (hz : z ∈ uIcc (y-b) (y+b)) :
      HasDerivAt (fun w : ℝ => -1/(w-x)) (1/(z-x)^2) z := by
    rw [uIcc_of_le hlt.le] at hz
    simpa [Pi.div_def] using
      (hasDerivAt_const z (-1 : ℝ)).div ((hasDerivAt_id' z).sub_const x) (hne _ hz)
  have hc : ContinuousOn (fun w : ℝ => 1/(w-x)^2) (Icc (y-b) (y+b)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => pow_ne_zero _ (hne _ hw)
  have hden : 0 < (x-y)^2-b^2 := by
    have h := pow_lt_pow_left₀ hxy hb.le (by decide : 2 ≠ 0)
    rw [sq_abs] at h
    exact sub_pos.mpr h
  have hl := hne _ (left_mem_Icc.mpr hlt.le)
  have hr := hne _ (right_mem_Icc.mpr hlt.le)
  have hpole : pole (sites t r n) m i = fun z => m i * (1/(z-x)^2) := by
    ext z; rw [pole,mul_one_div]
  rw [hpole,integral_const_mul]
  apply congrArg (m i * ·)
  change (∫ z in Ioo (y-b) (y+b), 1/(z-x)^2) = len r n A/((x-y)^2-b^2)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt der (hc.intervalIntegrable_of_Icc hlt.le)]
  rw [show len r n A = 2*b by unfold b; ring]
  field_simp
  ring

lemma own_pole (hp : Placed k C ε t r) (i : I × Fin n) (m : I × Fin n → ℝ) :
    IntegrableOn (pole (sites t r n) m i) (region t r n i.1)ᶜ ∧
    (∫ z in (region t r n i.1)ᶜ, pole (sites t r n) m i z) =
      m i * (endWeight n i.2 / r i.1) := by
  let y := t i.1
  let b := len r n i.1 / 2
  let x := sites t r n i
  have hm : x ∈ Ioo (y-b) (y+b) := site_mem hp i
  have hu : (region t r n i.1)ᶜ = Iic (y-b) ∪ Ici (y+b) := by
    change (Ioo (y-b) (y+b))ᶜ = _
    ext z
    simp only [mem_compl_iff,mem_Ioo,mem_union,mem_Iic,mem_Ici]
    grind
  have hd : Disjoint (Iic (y-b)) (Ici (y+b)) :=
    Iic_disjoint_Ici.mpr (not_le.mpr (hm.1.trans hm.2))
  obtain ⟨hl,he⟩ := left_pole hm.1 (m i)
  obtain ⟨hr,hf⟩ := right_pole hm.2 (m i)
  rw [hu]
  refine ⟨hl.union hr,?_⟩
  change (∫ z in Iic (y-b) ∪ Ici (y+b), m i/(z-x)^2) = _
  rw [setIntegral_union hd measurableSet_Ici hl hr,he,hf]
  have h₁ : x-(y-b) = r i.1*((i.2.val:ℝ)+1) := by
    unfold x y b sites mid len grid; ring
  have h₂ : y+b-x = r i.1*((n:ℝ)-i.2.val) := by
    unfold x y b sites mid len grid; ring
  rw [h₁,h₂,endWeight]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


/-- Exact contribution of each pole after removing the other blocks. -/
lemma exterior_pole (hp : Placed k C ε t r) (hn : n ≤ 43) (hn' : 0 < n)
    (i : I × Fin n) (m : I × Fin n → ℝ) :
    (∫ z in (occupied (sites t r n) (radii r n))ᶜ, pole (sites t r n) m i z) =
      m i * (endWeight n i.2 / r i.1 -
        ∑ A ∈ Finset.univ.erase i.1, charge t r n A (sites t r n i)) := by
  let s := ⋃ A ∈ Finset.univ.erase i.1, region t r n A
  let q := occupied (sites t r n) (radii r n)
  have hs : s ⊆ (region t r n i.1)ᶜ := by
    intro z hz
    obtain ⟨A,hA,hz⟩ := mem_iUnion₂.mp hz
    exact Set.disjoint_left.mp (disjoint hp hn (Finset.mem_erase.mp hA).1) hz
  have hu : qᶜ ∪ s = (region t r n i.1)ᶜ := by
    unfold q
    rw [occupied_eq hp hn']
    ext z
    constructor
    · rintro (hz|hz)
      · exact fun h => hz (mem_iUnion.mpr ⟨i.1,h⟩)
      · exact hs hz
    · intro hz
      by_cases ht : z ∈ ⋃ i, region t r n i
      · obtain ⟨A,hA⟩ := mem_iUnion.mp ht
        have ha : A ≠ i.1 := fun h => hz (h ▸ hA)
        exact Or.inr (mem_iUnion₂.mpr ⟨A,Finset.mem_erase.mpr ⟨ha,Finset.mem_univ _⟩,hA⟩)
      · exact Or.inl ht
  have hd : Disjoint qᶜ s := by
    unfold q
    rw [occupied_eq hp hn']
    refine Set.disjoint_left.mpr fun z hz hs' => ?_
    obtain ⟨A,_,hA⟩ := mem_iUnion₂.mp hs'
    exact hz (mem_iUnion.mpr ⟨A,hA⟩)
  have hm : MeasurableSet s :=
    MeasurableSet.biUnion (Finset.countable_toSet _) (fun _ _ => measurableSet_Ioo)
  obtain ⟨hi,he⟩ := own_pole hp i m
  have hh := setIntegral_union hd hm
    (pole_integrableOn_exterior (admissible hp hn hn') m i) (hi.mono_set hs)
  rw [hu,he] at hh
  have ht : (∫ z in s, pole (sites t r n) m i z) =
      m i * ∑ A ∈ Finset.univ.erase i.1, charge t r n A (sites t r n i) := by
    unfold s
    rw [integral_biUnion_finset (s := region t r n) _ (fun _ _ => measurableSet_Ioo)
      (fun _ _ _ _ h => disjoint hp hn h)
      (fun A hA => hi.mono_set (fun _ hz => hs (mem_iUnion₂.mpr ⟨A,hA,hz⟩))),
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ hA => remote_pole hp hn i (Finset.mem_erase.mp hA).1 m)
  rw [ht] at hh
  rw [mul_sub,eq_sub_iff_add_eq]
  exact hh.symm

theorem exterior_formula (hp : Placed k C ε t r) (hn : n ≤ 43) (hn' : 0 < n)
    (m : I × Fin n → ℝ) :
    exterior (sites t r n) (radii r n) m = ∑ i, m i * (endWeight n i.2 / r i.1 -
        ∑ A ∈ Finset.univ.erase i.1, charge t r n A (sites t r n i)) := by
  rw [exterior_eq_sum (admissible hp hn hn')]
  exact Finset.sum_congr rfl (fun i _ => exterior_pole hp hn hn' i m)

end Packet
end WeightedHilbert.Rate
