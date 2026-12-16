import Mathlib.MeasureTheory.Integral.DominatedConvergence
import WeightedHilbert.ReserveTerminal

/-!
# Viewing a unit string from the far left

Section 10. The forward integrand is bounded by the exponent and the
truncated backward integrand by four times the exponent. We first pass
to the limit for these integrals, then in the finite sum over the sites.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace WeightedHilbert.Reserve
open Strings Stopping

variable {n : ℕ} {r l : Fin n → Ray} {D c : ℝ} {E : Ends}

def area (s sb : Ray) : ℝ :=
  (∫ v in Ioi (0 : ℝ), s.K v) + (∫ v in Ioi (0 : ℝ), sb.K v)

lemma forward_limit {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (forward f) (𝓝[>] 0) (𝓝 (∫ v in Ioi (0 : ℝ), f v)) := by
  unfold forward
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun y v => f v / (1+y*v)^2) (fun v => ‖f v‖) ?_ ?_ (Integrable.norm hf) ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (forward_int hf (le_of_lt hy)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
    have h := mul_pos (show 0 < y from hy) (show 0 < v from hv)
    have h1 : 1 ≤ (1+y*v)^2 := by nlinarith [sq_nonneg (y*v)]
    rw [norm_div,Real.norm_eq_abs ((1+y*v)^2),abs_of_nonneg (sq_nonneg _)]
    exact div_le_self (norm_nonneg _) h1
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v _ => ?_
    have ht : ContinuousAt (fun y => f v / (1+y*v)^2) (0:ℝ) := by fun_prop (disch := norm_num)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ht.tendsto

lemma backward_limit {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (backward f) (𝓝[>] 0) (𝓝 (∫ v in Ioi (0 : ℝ), f v)) := by
  let G := fun y : ℝ => (Ioo (0 : ℝ) (1/(2*y))).indicator (fun v => f v / (1-y*v)^2)
  have he : backward f = fun y => ∫ v in Ioi (0 : ℝ), G y v := by
    funext y
    unfold backward G
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (F := G)
    (fun v => 4 * ‖f v‖) ?_ ?_ ((Integrable.norm hf).const_mul 4) ?_
  · filter_upwards with y
    have hm : Measurable (fun v : ℝ => (1-y*v)^2) := by fun_prop
    exact ((Integrable.aestronglyMeasurable hf).aemeasurable.div
      hm.aemeasurable).aestronglyMeasurable.indicator measurableSet_Ioo
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v _ => ?_
    have hy' : 0 < y := hy
    unfold G
    by_cases hv : v ∈ Ioo 0 (1/(2*y))
    · rw [indicator_of_mem hv,norm_div,Real.norm_eq_abs ((1-y*v)^2),abs_of_nonneg (sq_nonneg _)]
      have h := (lt_div_iff₀ (by positivity : 0 < 2*y)).mp hv.2
      have h1 : (1:ℝ)/4 ≤ (1-y*v)^2 := by nlinarith [sq_nonneg (y*v-1/2)]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h1).trans_eq (by ring)
    · rw [indicator_of_notMem hv,norm_zero]
      positivity
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
    have ht : ContinuousAt (fun y => f v / (1-y*v)^2) (0:ℝ) := by fun_prop (disch := norm_num)
    have hv' : 0 < v := hv
    refine Tendsto.congr' ?_ (show Tendsto (fun y => f v / (1-y*v)^2) (𝓝[>] 0) (𝓝 (f v)) by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ht.tendsto)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ)<1/(2*v))] with y hy
    have h := (lt_div_iff₀ (by positivity : 0 < 2*v)).mp hy.2
    have hy' := hy.1
    have he' : v ∈ Ioo 0 (1/(2*y)) := ⟨hv',(lt_div_iff₀ (by positivity)).mpr (by linarith)⟩
    exact (indicator_of_mem he' (fun t => f t / (1-y*t)^2)).symm

lemma J_limit {s sb : Ray} (hs : Good s 1) (hb : Good sb 1) :
    Tendsto (fun y => J s sb y 1) (𝓝[>] 0) (𝓝 (area s sb)) := by
  have hk : k sb 1 = sb.K := by ext; simp [k,ell]
  unfold J area
  simp only [hk]
  exact (forward_limit hs.K_int).add (backward_limit hb.K_int)

lemma entry_small (ht : TableRows E c 0 0 0 r l)
    (hz : ∀ z ∈ Icc (0:ℝ) (1/1000), (1-z)*E.Z 1 z = D)
    (i : Fin n) (hi : i.val = 0) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) (1/1000)) :
    B (r i) (l i) y 1 ≤ D / (1-y) := by
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
  have hw := w_le ⟨sigma_pos,sigma_lt_one.le⟩ hy'
  have he : Across 1 0 σ 1 := Or.inr (Or.inl ⟨rfl,rfl,rfl,sigma_pos,le_rfl⟩)
  obtain ⟨z,hz',he'⟩ := ((ht.left i hi).2 1 σ 1 he).2 y hy' (by linarith [hy.2])
  rw [one_mul,hz z ⟨(w_pos sigma_pos hy').le.trans hz'.1,hz'.2.trans hy.2⟩,mul_comm] at he'
  exact (le_div_iff₀ (sub_pos.mpr hy'.2)).mpr he'

def shifted (s sb : Ray) (k : ℝ) (y : ℝ) : ℝ :=
  J s sb (y/(1+k*y)) 1 / (1+k*y)^2

lemma shifted_eq (s sb : Ray) {k y : ℝ} (hk : 0 ≤ k) (hy : 0 < y) :
    y^2 * shifted s sb k y = J s sb (1/(1/y + k)) 1 / (1/y + k)^2 := by
  have h : 0 < 1/y+k := by positivity
  rw [shifted,show y/(1+k*y) = 1/(1/y + k) by field_simp]
  field_simp

lemma shifted_limit {s sb : Ray} (hs : Good s 1) (hb : Good sb 1) {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (shifted s sb k) (𝓝[>] 0) (𝓝 (area s sb)) := by
  have hu : Tendsto (fun y => y/(1+k*y)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have ht : ContinuousAt (fun y => y/(1+k*y)) 0 := by fun_prop (disch := norm_num)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ht.tendsto
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have h : 0 < y := hy
      exact (show 0 < y/(1+k*y) by positivity)
  have hv : ContinuousAt (fun y => (1+k*y)^2) 0 := by fun_prop
  simpa [Function.comp_def,shifted] using
    ((J_limit hs hb).comp hu).div
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) hv.tendsto) (by norm_num)

lemma remainder_eq {y k : ℝ} (hk : 0 ≤ k) (hy : 0 < y) (h1 : y < 1) (D : ℝ) :
    y^2 * (D * (k+1) / ((1-y)*(1+k*y))) + D/(1/y+k) = D/(1-y)/(1/y) := by
  have h : 0 < 1/y+k := by positivity
  have h' : 0 < 1-y := by linarith
  field_simp
  ring

theorem unroll (he : Common E D) (ht : TableRows E c 0 0 0 r l)
    (hz : ∀ z ∈ Icc (0:ℝ) (1/1000), (1-z)*E.Z 1 z = D) (hn : 0 < n)
    {y : ℝ} (hy : y ∈ Ioc (0:ℝ) (1/1000)) :
    ∑ i, shifted (r i) (l i) i.val y ≤ D * (n+1) / ((1-y)*(1+n*y)) := by
  let d := fun i : Fin n => 1/y + (i.val : ℝ)
  have hs (i j : Fin n) (h : i.val+1 = j.val) : d j = d i + 1 := by
    simp [d, ← h, add_assoc]
  have hL (i : Fin n) (h : i.val+1 = n) : 1/y + (n:ℝ) = d i + 1 := by
    simp only [d,← h,Nat.cast_add,Nat.cast_one,add_assoc]
  let i : Fin n := ⟨0,hn⟩
  have hy' := hy.1
  have h1 : y < 1 := by linarith [hy.2]
  have hi : d i = 1/y := by simp [d,i]
  have hi' : 1 ≤ d i := by rw [hi]; exact (one_le_div hy').mpr h1.le
  have h := along_suffix (along_right he ht) d _ hs hL i hi'
  rw [hi,one_div_one_div] at h
  have h' := h.trans (div_le_div_of_nonneg_right
    (entry_small ht hz i rfl hy) (by positivity))
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hy'), ← add_le_add_iff_right (D/(1/y+(n:ℝ))),
    remainder_eq (by positivity) hy' h1 D, Finset.mul_sum]
  simpa only [suffix,show i.val=0 from rfl,Nat.zero_le,if_true,d,
    shifted_eq _ _ (Nat.cast_nonneg _) hy'] using h'

theorem sum_area_le (he : Common E D) (ht : TableRows E c 0 0 0 r l)
    (hz : ∀ z ∈ Icc (0:ℝ) (1/1000), (1-z)*E.Z 1 z = D) (hn : 0 < n) :
    ∑ i, area (r i) (l i) ≤ D * (n+1) := by
  have h1 : (1:ℝ) ∈ Icc ρ 1 := ⟨rho_lt_one.le,le_rfl⟩
  have hf : Tendsto (fun y => ∑ i, shifted (r i) (l i) i.val y) (𝓝[>] 0)
      (𝓝 (∑ i, area (r i) (l i))) := by
    refine tendsto_finset_sum _ fun i _ => ?_
    exact shifted_limit (ht.goodR i 1 h1) (ht.goodL i 1 h1) (Nat.cast_nonneg _)
  have hg : Tendsto (fun y => D * (n+1) / ((1-y)*(1+n*y))) (𝓝[>] (0:ℝ))
      (𝓝 (D * (n+1))) := by
    have ht' : ContinuousAt (fun y => D * (n+1) / ((1-y)*(1+n*y))) (0:ℝ) := by
      fun_prop (disch := norm_num)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ht'.tendsto
  refine le_of_tendsto_of_tendsto hf hg ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/1000)] with y hy
  exact unroll he ht hz hn hy

end WeightedHilbert.Reserve
