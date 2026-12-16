import WeightedHilbert.BearingLocalCollect
import WeightedHilbert.BearingLocalChoose
import WeightedHilbert.BearingBandSequence

/-!
# Logarithmic dependence on the number of diagonals

Choose the cutoff for the expansion factors to be L/t², where
L = 1 + log(2K). This makes the extra term from the cutoff exactly tW.
-/
noncomputable section
open Finset
namespace WeightedHilbert.Bearing.Band.Local

def CrossEstimate (μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n K : ℕ} {x b : Fin n → ℝ},
    1 ≤ K → 2 ≤ n → StrictMono x → Nearest x b →
    ∀ (u : Fin n → ℂ) (t : ℝ), 0 < t → t ≤ 1 →
      |partialSum x u K - grouped x b u K| ≤
        C * (t * W b u + (lengthLog K)^4 * defect x b u μ / t^7)

def Estimate (a μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n K : ℕ} {x b : Fin n → ℝ},
    1 ≤ K → 2 ≤ n → StrictMono x → Nearest x b →
    ∀ (u : Fin n → ℂ) (t : ℝ), 0 < t → t ≤ 1 →
      |partialSum x u K - (blockWeight 42 b u * value 42 a K +
        blockWeight 43 b u * value 43 a K)| ≤
        C * (t * W b u + (lengthLog K)^4 * defect x b u μ / t^7)

variable {m : ℕ} {f : Tab.Data.Files} {a μ : ℝ}

theorem cross_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) : CrossEstimate μ := by
  obtain ⟨C,hC,hs⟩ := choose_of_checks hr ht hc
  obtain ⟨D,hD,h⟩ := collect
  refine ⟨D * (1+C),by positivity,?_⟩
  intro n K x b hk hn hx hb u t hp ho
  have hl : 1 ≤ lengthLog K / t^2 :=
    (one_le_div (by positivity)).mpr
      ((pow_le_one₀ hp.le ho).trans (length_le hk))
  obtain ⟨r,hr',hp'⟩ := hs hn hx hb u _ hl
  have hd := (Polar.setup hr ht hc hn hx hb).defect_nn u
  refine (h hk hx hb.toAdmissible hp ho hr' u).trans ?_
  refine (mul_le_mul_of_nonneg_left (paid hk hp hd hp') hD.le).trans_eq ?_
  unfold factor
  ring

theorem estimate_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hc : Crossing a μ) : Estimate a μ := by
  obtain ⟨C,hC,h⟩ := cross_of_checks hr ht hc
  obtain ⟨D,hD,h'⟩ := inner hr ht hc
  refine ⟨C+D,by positivity,?_⟩
  intro n K x b hk hn hx hb u t hp ho
  have hd := (Polar.setup hr ht hc hn hx hb).defect_nn u
  have he : model b u a K = _ := collect_length hb.pos u (fun k => value k a K)
  rw [← he,add_mul]
  refine (abs_sub_le _ (grouped x b u K) _).trans (add_le_add
    (h hk hn hx hb u t hp ho) ((h' hn hx hb u K t hp ho).trans ?_))
  apply mul_le_mul_of_nonneg_left _ hD.le
  apply add_le_add le_rfl
  have hh := mul_le_mul_of_nonneg_right (factor_large (length_le hk) hp ho) hd
  rwa [factor,div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div] at hh

end WeightedHilbert.Bearing.Band.Local
