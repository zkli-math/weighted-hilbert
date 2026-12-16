import WeightedHilbert.ExampleAlgebra
import WeightedHilbert.ExampleJoin
import WeightedHilbert.Statement
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A finite failure of the constant pi

The verification only needs lower bounds for the radii. Passing to
the true spacings can only decrease the denominator.
-/
noncomputable section
open ComplexConjugate Finset
namespace WeightedHilbert.Example

variable {L : List Site}

lemma increasing (h : valid L = true) : StrictMono (points L) := by
  intro i j hij
  have ha := List.pairwise_iff_get.mp (separated h) i j hij
  unfold points
  exact_mod_cast lt_of_apart (site_ok h (L.get_mem i)) ha

lemma radii_ok (h : valid L = true) : Admissible (points L) (radii L) := by
  constructor
  · intro i
    unfold radii
    exact_mod_cast ((within_iff _).mp (site_ok h (L.get_mem i))).1
  intro i j hij
  have hp := List.pairwise_iff_get.mp (separated h)
  rcases lt_or_gt_of_ne hij with ht | ht
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (increasing h ht)),le_sub_iff_add_le']
    unfold radii points
    exact_mod_cast ((apart_iff _ _).mp (hp i j ht)).1
  · rw [abs_of_pos (sub_pos.mpr (increasing h ht)),le_sub_iff_add_le']
    unfold radii points
    exact_mod_cast ((apart_iff _ _).mp (hp j i ht)).2

theorem weight_spacing (hn : 2 ≤ L.length) (h : valid L = true) :
    W (spacing hn (points L)) (weights L) ≤ (total L : ℝ) := by
  apply le_trans _ (weight_bound h)
  have hm := nearest_spacing hn (increasing h).injective
  unfold W weight
  apply sum_le_sum
  intro i _
  obtain ⟨j,hij,he⟩ := hm.attains i
  exact div_le_div_of_nonneg_left (mass_nonneg _ _) ((radii_ok h).pos i)
    (((radii_ok h).sep i j hij).trans_eq he)

def Counter (n : ℕ) (hn : 2 ≤ n) : Prop :=
  ∃ (y : Fin n → ℕ) (A B : Fin n → ℤ),
    let x := fun j => (y j : ℝ)
    let u := fun j => (⟨(A j:ℝ),(B j:ℝ)⟩ : ℂ)
    StrictMono x ∧
      (314159268 / 100000000 : ℝ) * (∑ i, ‖u i‖^2 / spacing hn x i) <
        ‖∑ i, ∑ j ∈ univ.erase i, conj (u i) * u j / ((x i - x j : ℝ) : ℂ)‖

theorem realize {n s : ℕ} {w : ℤ} {hn : 2 ≤ n} (h : Details L n w)
    (hs : score L = s)
    (hk : (314159268 / 100000000 : ℝ) * w < (s:ℝ) - (offset:ℝ) * n * ((n:ℝ)-1)) :
    Counter n hn := by
  have e := h.size
  subst n
  refine ⟨fun i => (L.get i).x, fun i => (L.get i).re, fun i => (L.get i).im,
    increasing h.ok, ?_⟩
  have hw := weight_spacing hn h.ok
  rw [h.cost] at hw
  have hh := score_bound h.ok
  rw [hs] at hh
  change (314159268 / 100000000 : ℝ) *
    (∑ i, ‖weights L i‖^2 / spacing hn (points L) i) <
    ‖∑ i, ∑ j ∈ univ.erase i, conj (weights L i) * weights L j /
      ((points L i - points L j : ℝ) : ℂ)‖
  rw [off_diagonal,norm_hilbertSum]
  simp only [W, weight, mass, Complex.normSq_eq_norm_sq] at hw
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (by norm_num))
    (hk.trans_le ((sub_le_iff_le_add'.mpr hh).trans (le_abs_self _)))

theorem threshold_gt_pi : Real.pi < (314159268 / 100000000 : ℝ) := by
  linarith only [Real.pi_lt_d20]

end WeightedHilbert.Example
