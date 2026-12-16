import WeightedHilbert.Necessary

/-!
# A lower bound from two finite lists

Both lengths use the same parameter in the insertion inequality.
Add the two tests first and eliminate that parameter by AM-GM.
This argument uses no crossing estimate or table calculation.
-/

noncomputable section
namespace WeightedHilbert.Pair
variable {n m : ℕ}

def W (u : Fin n → ℂ) : ℝ := ∑ i, mass u i
def B (u : Fin n → ℂ) : ℝ := Complex.normSq (∑ i, u i) / ((n:ℝ)+1)

def numerator (u : Fin n → ℂ) (v : Fin m → ℂ) : ℝ :=
  H (grid n) u + H (grid m) v +
    2 * Real.sqrt ((diag n u + diag m v) * (B u+B v))

def value (u : Fin n → ℂ) (v : Fin m → ℂ) : ℝ :=
  numerator u v / (W u + W v)

lemma diag_nonneg (u : Fin n → ℂ) : 0 ≤ diag n u := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (mass_nonneg _ _)
  have h : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  unfold endWeight
  exact add_nonneg (by positivity) (one_div_nonneg.mpr (sub_nonneg.mpr h.le))

lemma B_nonneg (u : Fin n → ℂ) : 0 ≤ B u :=
  div_nonneg (Complex.normSq_nonneg _) (by positivity)

lemma expand (u : Fin n → ℂ) (t : ℝ) :
    model n t u = H (grid n) u + t * diag n u + B u / t := by
  rw [model, B, div_div, mul_comm t ((n:ℝ)+1)]

lemma sum_models (u : Fin n → ℂ) (v : Fin m → ℂ) (t : ℝ) :
    model n t u + model m t v =
      H (grid n) u + H (grid m) v +
        (t * (diag n u + diag m v) + (B u + B v)/t) := by
  rw [expand,expand]
  ring

lemma mean_bound {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*Real.sqrt (x*y) ≤ t*x + y/t := by
  have he : t*x*(y/t) = x*y := by field_simp
  have h : Real.sqrt (x*y) ≤ (t*x+y/t)/2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith only [sq_nonneg (t*x-y/t),he]
  linarith only [h]

theorem le_models (u : Fin n → ℂ) (v : Fin m → ℂ) {t : ℝ} (ht : 0 < t) :
    numerator u v ≤ model n t u + model m t v := by
  rw [numerator,sum_models]
  exact add_le_add le_rfl (mean_bound ht (add_nonneg (diag_nonneg _) (diag_nonneg _))
    (add_nonneg (B_nonneg _) (B_nonneg _)))

theorem bound (u : Fin n → ℂ) (v : Fin m → ℂ) {c : ℝ} (hc : Works c) :
    numerator u v ≤ c*(W u+W v) := by
  obtain ⟨t,ht,h⟩ := Works.progressions hc
  rw [mul_add]
  exact (le_models u v ht).trans (add_le_add (h n u) (h m v))

theorem lower {u : Fin n → ℂ} {v : Fin m → ℂ} (hp : 0 < W u + W v)
    {c : ℝ} (hc : Works c) : value u v ≤ c :=
  (div_le_iff₀ hp).mpr (bound u v hc)

end WeightedHilbert.Pair
