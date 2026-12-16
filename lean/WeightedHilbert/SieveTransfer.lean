import WeightedHilbert.SieveSampling
import WeightedHilbert.SieveAverage

/-!
# Sharp transfer to the large sieve

Apply the continuous mean-square estimate to m consecutive translates
of the original frequencies. Sampling between the extreme points, or
between their exterior neighbours, saves one in the resulting bounds.
-/

noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace WeightedHilbert.Sieve
open Dirichlet

variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {c : ℝ}

def copies (x : ι → ℝ) (m : ℕ) (i : ι × Fin m) := x i.1 + nodes m i.2
def repeatValues {α : Type} (v : ι → α) (m : ℕ) (i : ι × Fin m) := v i.1

theorem total_copies (u : ι → ℂ) (m : ℕ) : total (repeatValues u m) = m*total u := by
  simp [total,mass,repeatValues,Fintype.sum_prod_type,Finset.mul_sum]

theorem W_copies (b : ι → ℝ) (u : ι → ℂ) (m : ℕ) :
    W (repeatValues b m) (repeatValues u m) = m*W b u := by
  simp [W,weight,mass,repeatValues,Fintype.sum_prod_type,Finset.mul_sum]

theorem energy_copies (x : ι → ℝ) (u : ι → ℂ) (m : ℕ) (t : ℝ) :
    energyAt (copies x m) (repeatValues u m) t =
      energyAt x u t * energyAt (nodes m) 1 t := by
  have he (i : ι) (k : Fin m) :
      rotate (copies x m) (repeatValues u m) t (i,k) =
        rotate x u t i * rotate (nodes m) 1 t k := by
    simp only [rotate,copies,repeatValues,Pi.one_apply,one_mul,
      Complex.ofReal_add,mul_add,Complex.exp_add,mul_assoc]
  rw [energyAt,energyAt,energyAt,← Complex.normSq_mul,Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  simp only [he]

theorem integral_bound (hc : Works c) (hx : Circular x b) (u : ι → ℂ) {m : ℕ}
    (hm : 0 < m) (l r : ℝ) :
    |(∫ t in l..r, energyAt x u t * kernel m t) - (r-l)/P * total u| ≤ c/π * W b u := by
  have hp := P_pos
  have hb : Admissible (copies x m) (repeatValues b m) := translated hx m
  have hs := mean_bound hc hb (repeatValues u m) l r
  rw [total_copies,W_copies] at hs
  have he (t : ℝ) : energyAt x u t * kernel m t =
      energyAt (copies x m) (repeatValues u m) t / (P*m) := by
    rw [kernel,energy_copies,mul_div_assoc]
  have eq : (r-l)/P * total u = (r-l)*(m * total u)/(P*m) := by
    field_simp
  simp only [he]
  rw [eq,intervalIntegral.integral_div,← sub_div,abs_div,
    abs_of_pos (mul_pos hp (by positivity)),div_le_iff₀ (mul_pos hp (by positivity))]
  exact hs.trans_eq (by unfold P;field_simp)

theorem sample_interval (hc : Works c) (hx : Circular x b)
    (u : ι → ℂ) (n : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 P) :
    |sample x u (n+1) - (P*n+s-(-s))/P * total u| ≤ c/π * W b u := by
  have hl : -s ∈ Ioo (-P) 0 := ⟨neg_lt_neg hs.2,neg_neg_of_pos hs.1⟩
  have he := sampling (continuous_energy x u) hl hs n
  apply le_of_tendsto ((he.sub_const ((P*n+s-(-s))/P * total u)).abs)
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact integral_bound hc hx u hm _ _

theorem sample_closed (hc : Works c) (hx : Circular x b)
    (u : ι → ℂ) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 P) :
    |sample x u (n+1) - (P*n+s-(-s))/P * total u| ≤ c/π * W b u := by
  have h₁ : IsClosed {t | |sample x u (n+1) - (P*n+t-(-t))/P * total u| ≤ c/π * W b u} :=
    isClosed_le (by fun_prop) continuous_const
  have h₂ : closure (Ioo (0:ℝ) P) ⊆
      {t | |sample x u (n+1) - (P*n+t-(-t))/P * total u| ≤ c/π * W b u} :=
    closure_minimal (fun _ ht => sample_interval hc hx u n ht) h₁
  rw [closure_Ioo P_pos.ne] at h₂
  exact h₂ hs

theorem both (hc : Works c) : Both (c/π) := by
  intro I _ x b hx u N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hp := P_pos
  have ht := (abs_le.mp (sample_closed hc hx u n (left_mem_Icc.mpr hp.le))).2
  have hb := (abs_le.mp (sample_closed hc hx u n (right_mem_Icc.mpr hp.le))).1
  rw [show (P*n+0-(-0))/P = n by field_simp; ring] at ht
  rw [show (P*n+P-(-P))/P = n+2 by field_simp; ring] at hb
  rw [Nat.cast_succ,← le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [ht,hb]

theorem upper_iff {A : ℝ} : Upper A 1 ↔ Works (π*A) := by
  refine ⟨fun h => Upper.works (Upper.weaken h zero_le_one),fun h => ?_⟩
  have he : Both (π*A/π) := both h
  rw [mul_div_cancel_left₀ _ Real.pi_pos.ne'] at he
  intro I _ x b hb u N hn
  exact he.upper x b hb u N hn

theorem both_iff {A : ℝ} : Both A ↔ Works (π*A) := by
  refine ⟨fun h => upper_iff.mp h.upper,fun h => ?_⟩
  have he : Both (π*A/π) := both h
  rwa [mul_div_cancel_left₀ _ Real.pi_pos.ne'] at he

end WeightedHilbert.Sieve
