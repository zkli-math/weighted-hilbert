import WeightedHilbert.BearingScalarKernel

/-!
# Moving the cutoff in a single passing price

The interval traversed by the endpoint lies to the right of 1/2.
There the passing profile is at most 28. The resulting price
difference is linear in the displacement.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Bearing.Scalar

variable {f : ℝ → ℝ} {s t d : ℝ}

private lemma endpoint (hf : RayEst f) (hd : 1 ≤ d) (hs : d ≤ s) (hst : s ≤ t) :
    |∫ v in Ico (s/2) (t/2), f v / (t-v)^2| ≤ 56*(t-s)/d^2 := by
  have hd' : 0 < d := by linarith
  have hsub : Ico (s/2) (t/2) ⊆ Ioo 0 (t/2) :=
    fun _ hv => ⟨lt_of_lt_of_le (by linarith) hv.1,hv.2⟩
  have hi := (leftward_int hf (hd'.trans_le (hs.trans hst))).mono_set hsub
  have hn : 0 ≤ ∫ v in Ico (s/2) (t/2), f v / (t-v)^2 :=
    setIntegral_nonneg measurableSet_Ico
      (fun v hv => div_nonneg (hf.nn _ (hsub hv).1) (sq_nonneg _))
  rw [abs_of_nonneg hn]
  refine le_trans (setIntegral_mono_on hi
    (integrableOn_const (C := 28*(4/d^2)) measure_Ico_lt_top.ne)
    measurableSet_Ico (fun v hv => ?_)) ?_
  · have hb : 1/2 ≤ v := by linarith [hv.1]
    have hx : d/2 ≤ t-v := by linarith [hv.2]
    rw [← mul_one_div]
    exact mul_le_mul (hf.bound v hb) (one_sq hd' hx) (by positivity) (by norm_num)
  · rw [setIntegral_const,Real.volume_real_Ico,max_eq_left (by linarith),smul_eq_mul]
    exact le_of_eq (by ring)

lemma move_leftward (hf : RayEst f) (hd : 1 ≤ d) (hs : d ≤ s) (hst : s ≤ t) :
    |leftward f s - leftward f t| ≤ 6456*(t-s)/d^2 := by
  have hs' : 0 < s := by linarith
  have hcut : s/2 ≤ t/2 := by linarith
  have hi := leftward_int hf (hs'.trans_le hst)
  have h1 := hi.mono_set (Ioo_subset_Ioo le_rfl hcut)
  have h2 := hi.mono_set (show Ico (s/2) (t/2) ⊆ Ioo 0 (t/2) from
    fun _ hv => ⟨lt_of_lt_of_le (half_pos hs') hv.1,hv.2⟩)
  have he := shift_bound (p := fun v => s-v) (q := fun v => t-v) hf
    Ioo_subset_Ioi_self measurableSet_Ioo hd hst
    (fun v hv => by linarith [hv.2]) (fun _ _ => by ring) (leftward_int hf hs') h1
  have hh := endpoint hf hd hs hst
  have hdis : Disjoint (Ioo 0 (s/2)) (Ico (s/2) (t/2)) :=
    disjoint_left.mpr (fun _ hv hw => (not_le_of_gt hv.2) hw.1)
  unfold leftward
  rw [← Ioo_union_Ico_eq_Ioo (half_pos hs') hcut,
    setIntegral_union hdis measurableSet_Ico h1 h2, ← sub_sub]
  exact (abs_sub _ _).trans ((add_le_add he hh).trans_eq (by ring))

lemma move_rightward (hf : RayEst f) (hd : 1 ≤ d) (hs : d ≤ s) (hst : s ≤ t) :
    |rightward f s - rightward f t| ≤ 6400*(t-s)/d^2 := by
  have hs' : 0 < s := by linarith
  exact shift_bound (p := fun v => s+v) (q := fun v => t+v) hf
    (Set.Subset.rfl) measurableSet_Ioi hd hst
    (fun v hv => by linarith [mem_Ioi.mp hv]) (fun _ _ => by ring)
    (rightward_int hf hs') (rightward_int hf (hs'.trans_le hst))

variable {k : ℕ} {a μ : ℝ}
open Regular Mixture

def unitPay (a : ℝ) (i : Fin k) (s : ℝ) := J₀ (mass (vector k a)) i (1/s) / s^2

theorem unitPay_eq (a : ℝ) (i : Fin k) (hs : 0 < s) :
    unitPay a i s = rightward (K (mass (vector k a)) i) s +
      leftward (K (mass (vector k a)) i.rev) s := by
  rw [unitPay,J₀,add_div,← integral_div,← integral_div,
    forward_scale hs,backward_scale hs,cutoff_scale hs]
  rfl

theorem unitPay_bound (hc : Crossing a μ) (hk : k = 42 ∨ k = 43)
    (i : Fin k) (hd : 0 < d) (hs : d ≤ s) : |unitPay a i s| ≤ 3200/d^2 := by
  have hs' := hd.trans_le hs
  have h1 := bounded (p := fun v => s+v) (rayEst hc hk i)
    (Set.Subset.rfl) measurableSet_Ioi hd
    (fun v hv => by linarith [mem_Ioi.mp hv]) (rightward_int (rayEst hc hk i) hs')
  have h2 := bounded (p := fun v => s-v) (rayEst hc hk i.rev)
    Ioo_subset_Ioi_self measurableSet_Ioo hd
    (fun v hv => by linarith [hv.2]) (leftward_int (rayEst hc hk i.rev) hs')
  rw [unitPay_eq _ _ hs']
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma unitPay_ordered (hc : Crossing a μ) (hk : k = 42 ∨ k = 43)
    (i : Fin k) (hd : 1 ≤ d) (hs : d ≤ s) (hst : s ≤ t) :
    |unitPay a i s - unitPay a i t| ≤ 12856*|s-t|/d^2 := by
  have hs' : 0 < s := by linarith
  rw [unitPay_eq _ _ hs', unitPay_eq _ _ (hs'.trans_le hst),
    add_sub_add_comm, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
  exact (abs_add_le _ _).trans ((add_le_add
    (move_rightward (rayEst hc hk i) hd hs hst)
    (move_leftward (rayEst hc hk i.rev) hd hs hst)).trans_eq (by ring))

theorem unitPay_shift (hc : Crossing a μ) (hk : k = 42 ∨ k = 43)
    (i : Fin k) (hd : 1 ≤ d) (hs : d ≤ s) (ht : d ≤ t) :
    |unitPay a i s - unitPay a i t| ≤ 12856*|s-t|/d^2 := by
  rcases le_total s t with h|h
  · exact unitPay_ordered hc hk i hd hs h
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact unitPay_ordered hc hk i hd ht h

end WeightedHilbert.Bearing.Scalar
