import WeightedHilbert.Amplification
import WeightedHilbert.Phase
import WeightedHilbert.ReserveLimit

/-!
# A model bound on every length outside the regular range

Section 10. Adjoin the constant density to the poles. Its cost is
exactly the sum of the exponents of the rays, and is paid for by the
estimate from the left entrance.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Reserve
open Stopping Strings

variable {n : ℕ} {r l : Fin n → Ray} {a D c : ℝ} {E : Ends}

def reserved (r l : Fin n → Ray) (y : ℝ) : ℝ :=
  ∑ i, exponent (r i) (l i) 1 1 (grid n i) 1 y

def localCost (r l : Fin n → Ray) (i : Fin n) (y : ℝ) : ℝ :=
  siteCharge (grid n) (fun _ => 1) r l (fun _ => 1) (fun _ => 1) i y

lemma exp_int {s sb : Ray} (hs : Good s 1) (hb : Good sb 1) (z : ℝ) :
    Integrable (exponent s sb 1 1 z 1) ∧
    (∫ y, exponent s sb 1 1 z 1 y) = area s sb := by
  have h := split_integral (f := exponent s sb 1 1 z 1) (z := z)
    measurableSet_Ioi (Set.Subset.refl (Ioi 0)) zero_lt_one
    (by simp [exponent]) hs.K_int hb.K_int
    (fun v hv => by rw [exponent_right s sb 1 1 z zero_lt_one hv]; simp [k,ell])
    (fun v hv => by
      rw [exponent_left s sb 1 1 z zero_lt_one hv,indicator_of_mem (show v ∈ Ioi 0 from hv)]
      simp [k,ell])
  simpa [area] using h

lemma reserved_int (hr : ∀ i, Good (r i) 1) (hl : ∀ i, Good (l i) 1) :
    Integrable (reserved r l) ∧ (∫ y, reserved r l y) = ∑ i, area (r i) (l i) := by
  have h (i : Fin n) (_ : i ∈ Finset.univ) := (exp_int (hr i) (hl i) (grid n i)).1
  unfold reserved
  refine ⟨integrable_finset_sum _ h, ?_⟩
  rw [integral_finset_sum _ h]
  exact Finset.sum_congr rfl fun i _ => (exp_int (hr i) (hl i) (grid n i)).2

lemma extra_pointwise {x m C : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i) {R : ℝ}
    (hc : (∑ i, Real.exp (-C i)) + Real.exp (-R) = 1) (y : ℝ) :
    entropy x m 1 y ≤ R + ∑ i, m i * (C i / (y-x i)^2) := by
  let d := fun i : Option (Fin n) => i.elim 1 (fun j => pole x m j y)
  let cost := fun i : Option (Fin n) => i.elim R C
  have hd : ∀ i, 0 ≤ d i := by
    rintro (_|i)
    · exact zero_le_one
    · exact div_nonneg (hm i) (sq_nonneg _)
  have hc' : (∑ i, Real.exp (-cost i)) ≤ 1 := by
    rw [Fintype.sum_option,add_comm]
    exact hc.le
  have hj := entropy_le_cost d cost hd hc'
  simp only [Fintype.sum_option,d,cost,Option.elim_none,Option.elim_some,one_mul,
    ← sub_sub] at hj
  refine hj.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pole
  ring

lemma extra_schur (hr : ∀ i, Good (r i) 1) (hl : ∀ i, Good (l i) 1)
    {m : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i) :
    2 * Real.pi * energy (grid n) m 1 ≤
      (∑ i, area (r i) (l i)) + ∑ i, m i * ∫ y, localCost r l i y / (y-grid n i)^2 := by
  let f := fun i y => m i * (localCost r l i y / (y-grid n i)^2)
  have hf (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (f i) :=
    ((cost_integral (grid_strictMono n) (grid_admissible n).pos hr hl i).1).const_mul _
  have hbound : entropy (grid n) m 1 ≤ᶠ[ae volume] (fun y => reserved r l y + ∑ i, f i y) := by
    filter_upwards [ae_distinct (grid_strictMono n).injective] with y hy
    have hc := total_probability Finset.univ _
      (fun i => exponent (r i) (l i) 1 1 (grid n i) 1 y)
      hy.1 (fun i => exponent_pos (hr i) (hl i) zero_lt_one (hy.2 i))
    exact extra_pointwise hm hc y
  have hE := entropy_integrable phaseIdentity phaseMaximum (grid_strictMono n).injective
    hm zero_le_one
  have hi := integrable_finset_sum Finset.univ hf
  obtain ⟨hR,he⟩ := reserved_int hr hl
  have h := integral_mono_ae hE (hR.add hi) hbound
  simp only [Pi.add_apply] at h
  rw [integral_add hR hi, he, integral_finset_sum Finset.univ hf] at h
  rw [energy,mul_div_cancel₀ _ (show (2:ℝ)*Real.pi ≠ 0 by positivity)]
  refine h.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_))
  exact integral_const_mul (m i) (fun y => localCost r l i y / (y-grid n i)^2)

lemma extra_energy (he : Common E (2 * Real.pi * a))
    (ht : TableRows E c 0 0 0 r l)
    (hz : ∀ z ∈ Icc (0:ℝ) (1/1000), (1-z)*E.Z 1 z = 2 * Real.pi * a)
    (hn : 0 < n) (u : Fin n → ℂ) :
    energy (grid n) (mass u) 1 + a * diag n u - c * ∑ i, mass u i ≤ a * (n+1) := by
  have h1 : (1:ℝ) ∈ Icc ρ 1 := ⟨rho_lt_one.le,le_rfl⟩
  have hj := extra_schur (fun i => ht.goodR i 1 h1) (fun i => ht.goodL i 1 h1)
    (mass_nonneg u)
  have hs := hj.trans (add_le_add (sum_area_le he ht hz hn)
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (terminal he ht i) (mass_nonneg u i)))
  have heq : ∑ i, mass u i * (2 * Real.pi * c - 2 * Real.pi * a * endWeight n i) =
      2 * Real.pi * c * (∑ i, mass u i) - 2 * Real.pi * a * diag n u := by
    rw [diag,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq] at hs
  rw [← mul_le_mul_iff_right₀ (show 0 < 2 * Real.pi by positivity)]
  linarith only [hs]

lemma diag_mul (u : Fin n → ℂ) (z : ℂ) :
    diag n (fun i => z * u i) = Complex.normSq z * diag n u := by
  rw [diag,diag,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mass_mul,mul_left_comm]

/-- The unused terminal terms and the entrance at label 1 control
the complete model at every positive length outside [33,55]. -/
theorem outside_bound {E : Strings.Ends} {a c₀ : ℝ} {n : ℕ}
    (hc : Strings.Common E (2 * Real.pi * a)) (ht : Strings.TableCertificate E c₀)
    (hz : ∀ z ∈ Set.Icc (0:ℝ) (1/1000), (1-z)*E.Z 1 z = 2 * Real.pi * a)
    (hn : 0 < n) (hn' : ¬ (33 ≤ n ∧ n ≤ 55)) : ModelBound n a c₀ := by
  obtain ⟨r,l,hr⟩ := ht.extend (a:=0) (b:=0) (g:=0) hn (by simp [Strings.Small])
    (Or.inr ⟨fun h => hn' ⟨h.2.2.1,h.2.2.2⟩,rfl⟩)
  have ha : 0 < a := pos_of_mul_pos_right hc.D_pos (by positivity)
  intro u
  have hsq : Complex.normSq (∑ i, u i) ≤
      a * (n+1) * (c₀ * ∑ i, mass u i - H (grid n) u - a * diag n u) := by
    refine (discriminant (S := ∑ i, u i) ?_).2
    intro z
    have hi := extra_energy hc hr hz hn (fun i => z * u i)
    have he := phase_le_energy phaseIdentity phaseMaximum (grid_strictMono n).injective
      (fun i => z * u i) (r := 1) zero_le_one
    rw [diag_mul] at hi
    simp only [mass_mul,← Finset.mul_sum] at hi
    rw [phase,H_mul,← Finset.mul_sum,one_pow] at he
    linarith only [he,hi]
  rw [mul_comm (a * ((n:ℝ)+1))] at hsq
  have hd := (div_le_iff₀ (show 0 < a * ((n:ℝ)+1) by positivity)).mpr hsq
  unfold model
  linarith only [hd]

end WeightedHilbert.Reserve
