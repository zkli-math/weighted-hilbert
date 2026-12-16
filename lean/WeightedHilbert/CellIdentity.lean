import WeightedHilbert.CellAction
import WeightedHilbert.CellCross

/-!
# The sign changes for the original determinants

Returning to the n by n residual multiplies its determinant by a
nonnegative quantity. Since the two transformed determinants have
opposite signs, the residual determinants also have opposite signs.
-/
noncomputable section
namespace WeightedHilbert.Cells
open Matrix ComplexConjugate
open Algebraic (residual)
variable {n : ℕ} {V : Seeds}

def scaleDet (n : ℕ) (V : Seeds) (k : ℕ) : ℝ :=
  (H:ℝ)^Fintype.card (Index n) * Complex.normSq (columns n V).det *
    ((n:ℝ)+1) * (k/1000:ℝ)

theorem factor_nonneg (n : ℕ) (V : Seeds) (k : ℕ) : 0 ≤ scaleDet n V k := by
  have h : 0 < H := by decide
  have ht := Complex.normSq_nonneg (columns n V).det
  unfold scaleDet
  positivity

theorem factor (h : OK n V) (hn : n ≤ 43) {k : ℕ} (hk : 0 < k) (x : ℝ) :
    (matrix n V k (level x)).det =
      scaleDet n V k * (residual n (k/1000:ℝ) x).det.re := by
  have hr := Algebraic.P_special_residual n (show (0:ℝ) < (k/1000:ℝ) by positivity) x
  rw [Complex.ofReal_div,Complex.ofReal_ofNat] at hr
  have hh := congrArg Matrix.det (transform h hn k x)
  rw [← RingHom.map_det,Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_mul,
    Matrix.det_smul,← Algebraic.P_special_eval,hr] at hh
  have he : ((matrix n V k (level x)).det:ℂ) =
      (scaleDet n V k : ℂ) * conj (residual n (k/1000:ℝ) x).det := by
    change ((matrix n V k (level x)).det:ℂ) = _ at hh
    rw [hh,scaleDet,Complex.star_def]
    push_cast
    rw [← Complex.mul_conj]
    simp only [map_mul,map_pow,map_intCast,map_add,map_one,map_natCast,map_div₀,
      map_ofNat]
    ring
  simpa only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.conj_re] using congrArg Complex.re he

theorem signs_of_rows (h : OK n V) (hn : n = 42 ∨ n = 43)
    {s : ℕ} (hs : s ∈ Algebraic.cells n)
    {x : ℝ} (hx : x ∈ Set.Icc (31581133/10000000) (31581134/10000000)) :
    (residual n ((s:ℝ)/1000) x).det.re *
      (residual n (((s:ℝ)+1)/1000) x).det.re < 0 := by
  have hp := Algebraic.cells_pos hn hs
  have he := changes h hn hs (in_band hx)
  rw [factor h (by omega) hp, factor h (by omega) (Nat.succ_pos s),mul_mul_mul_comm] at he
  rw [Nat.cast_succ] at he
  exact neg_of_mul_neg_right he (mul_nonneg (factor_nonneg _ _ _) (factor_nonneg _ _ _))

end WeightedHilbert.Cells
