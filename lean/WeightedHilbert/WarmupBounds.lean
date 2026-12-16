import Mathlib.Analysis.Complex.ExponentialBounds
import WeightedHilbert.WarmupKernels

/-!
# A single profile for the upper bound in Appendix B

Integral bounds on adjacent intervals add with no correction. The step
constants have the form log(1+1/g), with cost log(1+g).
-/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace WeightedHilbert.Warmup

def rate (g : ℝ) : ℝ := log (1 + 1/g)

lemma rate_pos {g : ℝ} (hg : 0 < g) : 0 < rate g :=
  log_pos (lt_add_of_pos_right _ (by positivity))

lemma rate_cost {g : ℝ} (hg : 0 < g) : Stopping.F (rate g) = log (1+g) := by
  rw [Stopping.F, rate, exp_neg, exp_log (by positivity),
    show 1 - (1 + 1/g)⁻¹ = (1+g)⁻¹ by field_simp; ring, log_inv, neg_neg]

def cost (k : ℝ → ℝ) (v : ℝ) : ℝ := Stopping.F (k v) / v^2

structure Bounds (k : ℝ → ℝ) (s : Set ℝ) (a : ℝ) (j : ℝ → ℝ) : Prop where
  sub : s ⊆ Ioi 0
  pos : ∀ v ∈ s, 0 < k v
  mass : IntegrableOn k s
  int : IntegrableOn (cost k) s
  A : (∫ v in s, cost k v) ≤ a
  J : ∀ y : ℝ, 0 < y → (∫ v in s, k v * kernel y v) ≤ j y

variable {k q j j' : ℝ → ℝ} {s : Set ℝ} {a a' l r : ℝ}

lemma Bounds.congr (h : Bounds k s a j) (hs : MeasurableSet s) (he : EqOn q k s) :
    Bounds q s a j := by
  have he' : EqOn (cost q) (cost k) s := by
    intro v hv
    rw [cost, cost, he hv]
  refine ⟨h.sub, fun v hv => by rw [he hv]; exact h.pos v hv,
    (integrableOn_congr_fun he hs).mpr h.mass,
    (integrableOn_congr_fun he' hs).mpr h.int, ?_, ?_⟩
  · rw [setIntegral_congr_fun hs he']
    exact h.A
  · intro y hy
    apply le_trans _ (h.J y hy)
    exact le_of_eq (setIntegral_congr_fun hs fun v hv => by rw [he hv])

/-- Glue a step on the left to a profile on the remaining half-line. -/
def join (r : ℝ) (k q : ℝ → ℝ) (v : ℝ) : ℝ := if v ≤ r then k v else q v

lemma Bounds.join (h : Bounds k (Ioc l r) a j) (h' : Bounds q (Ioi r) a' j')
    (hlr : l ≤ r) :
    Bounds (Warmup.join r k q) (Ioi l) (a+a') (fun y => j y + j' y) := by
  have H : Bounds (Warmup.join r k q) (Ioc l r) a j :=
    h.congr measurableSet_Ioc fun v hv => if_pos hv.2
  have H' : Bounds (Warmup.join r k q) (Ioi r) a' j' :=
    h'.congr measurableSet_Ioi fun v hv => if_neg (not_le.mpr hv)
  have hd : Disjoint (Ioc l r) (Ioi r) := Ioc_disjoint_Ioi le_rfl
  rw [← Ioc_union_Ioi_eq_Ioi hlr]
  refine ⟨union_subset H.sub H'.sub, fun v hv => hv.elim (H.pos v) (H'.pos v),
    H.mass.union H'.mass, H.int.union H'.int, ?_, ?_⟩
  · rw [setIntegral_union hd measurableSet_Ioi H.int H'.int]
    exact add_le_add H.A H'.A
  · intro y hy
    rw [setIntegral_union hd measurableSet_Ioi
      (kernel_int measurableSet_Ioc H.sub H.mass hy)
      (kernel_int measurableSet_Ioi H'.sub H'.mass hy)]
    exact add_le_add (H.J y hy) (H'.J y hy)

lemma inverse_square_tail (hl : 0 < l) :
    IntegrableOn (fun x : ℝ => 1 / x^2) (Ioi l) ∧
    (∫ x in Ioi l, 1 / x^2) = 1 / l := by
  have hd : ∀ x ∈ Ici l, HasDerivAt (fun v : ℝ => -(1/v)) (1 / x^2) x := by
    intro x hx
    have hp := hl.trans_le hx
    convert ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hp.ne').neg using 1
    ring
  have hn : ∀ x ∈ Ioi l, 0 ≤ 1 / x^2 := fun x _ => by positivity
  have ht : Tendsto (fun v : ℝ => -(1/v)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht]
  ring

lemma inverse_square_step (hl : 0 < l) (hlr : l ≤ r) :
    IntegrableOn (fun x : ℝ => 1 / x^2) (Ioc l r) ∧
    (∫ x in Ioc l r, 1 / x^2) = 1/l - 1/r := by
  obtain ⟨hl₁,hl₂⟩ := inverse_square_tail hl
  obtain ⟨hr₁,hr₂⟩ := inverse_square_tail (hl.trans_le hlr)
  have h := hl₁.mono_set (Ioc_subset_Ioi_self : Ioc l r ⊆ Ioi l)
  refine ⟨h, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi hlr, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi h hr₁, hr₂] at hl₂
  exact eq_sub_of_add_eq hl₂

lemma single_step {g : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hg : 0 < g) :
    Bounds (fun _ => rate g) (Ioc l r) (log (1+g) * (1/l - 1/r))
      (fun y => rate g * step l r y) := by
  obtain ⟨h₁,h₂⟩ := inverse_square_step hl hlr
  have he : cost (fun _ => rate g) = fun v => log (1+g) * (1/v^2) := by
    ext v
    rw [cost, rate_cost hg, ← mul_div_assoc, mul_one]
  refine ⟨fun v hv => hl.trans hv.1, fun _ _ => rate_pos hg,
    integrableOn_const measure_Ioc_lt_top.ne, ?_, ?_, ?_⟩
  · rw [he]
    exact h₁.const_mul _
  · rw [he, integral_const_mul, h₂]
  · intro y hy
    rw [integral_const_mul, integrate_step hl hlr hy]

end WeightedHilbert.Warmup
