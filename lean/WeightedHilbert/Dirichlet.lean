import WeightedHilbert.DirichletExpansion

/-! The mean-square estimate in the introduction, for any finite set
of positive integer frequencies before taking logarithms. -/
noncomputable section
namespace WeightedHilbert

theorem Works.mean_square {c : ℝ} (hc : Works c) {ι : Type} [Fintype ι]
    {x b : ι → ℝ} (hb : Admissible x b) (u : ι → ℂ) (T : ℝ) :
    |(∫ t in (0:ℝ)..T, Dirichlet.energyAt x u t) - T * ∑ i, mass u i| ≤ 2*c*W b u := by
  rw [Dirichlet.mean_square hb.injective]
  have h := works_iff_aux.mp hc x b hb
  have he : W b (Dirichlet.rotate x u T) = W b u := by rw [W,Dirichlet.rotate_mass,W]
  have h₁ := h (Dirichlet.rotate x u T)
  rw [he] at h₁
  exact (abs_sub _ _).trans ((add_le_add h₁ (h u)).trans_eq (by ring))

namespace Dirichlet

lemma log_gap {j k : ℕ} (hj : 0 < j) (hjk : j < k) :
    1/((j:ℝ)+1) ≤ Real.log k - Real.log j := by
  have hj' : 0 < (j:ℝ) := by positivity
  have hk' : (j:ℝ)+1 ≤ k := by exact_mod_cast hjk
  have h := Real.log_le_sub_one_of_pos (show 0 < (j:ℝ)/(j+1) by positivity)
  rw [Real.log_div hj'.ne' (by positivity)] at h
  have he : (j:ℝ)/(j+1)-1 = -(1/((j:ℝ)+1)) := by field_simp; ring
  rw [he] at h
  linarith only [h,Real.log_le_log (by positivity) hk']

lemma log_separation {j k : ℕ} (hj : 0 < j) (hk : 0 < k) (hjk : j ≠ k) :
    1/((j:ℝ)+1) ≤ |Real.log j - Real.log k| := by
  rcases lt_or_gt_of_ne hjk with h | h
  · rw [abs_sub_comm]
    exact (log_gap hj h).trans (le_abs_self _)
  · have he : (k:ℝ) + 1 ≤ (j:ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h.le 1
    exact (one_div_le_one_div_of_le (by positivity) he).trans
      ((log_gap hk h).trans (le_abs_self _))

lemma log_admissible {s : Finset ℕ} (hs : ∀ j ∈ s, 0 < j) :
    Admissible (fun j : s => Real.log j.val) (fun j : s => 1/((j.val:ℝ)+1)) := by
  refine ⟨fun _ => by positivity,fun i j hij => ?_⟩
  exact log_separation (hs _ i.property) (hs _ j.property) (fun he => hij (Subtype.ext he))

end Dirichlet

/-- The error bound is uniform in T. The interval integral is oriented,
so the statement includes negative T as well. -/
theorem Works.dirichlet_mean_square {c : ℝ} (hc : Works c)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j) (u : ℕ → ℂ) (T : ℝ) :
    |(∫ t in (0:ℝ)..T, ‖∑ j ∈ s, u j * Complex.exp (Complex.I * t * Real.log j)‖^2) -
      T * ∑ j ∈ s, ‖u j‖^2| ≤ 2*c*∑ j ∈ s, ((j:ℝ)+1)*‖u j‖^2 := by
  have h := hc.mean_square (Dirichlet.log_admissible hs) (fun j : s => u j.val) T
  have hd (a b : ℝ) : a / (1 / b) = b * a := by simp [div_eq_mul_inv,mul_comm]
  simp only [← Finset.sum_coe_sort s]
  simpa only [Dirichlet.energyAt,Dirichlet.rotate,W,weight,mass,Complex.normSq_eq_norm_sq,
    hd] using h

end WeightedHilbert
