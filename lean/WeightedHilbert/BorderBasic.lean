import Mathlib.Algebra.QuadraticAlgebra
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import WeightedHilbert.AlgebraicEigen

/-!
# The two rational polynomials of Appendix A

The outer variable is the parameter t, and the inner variable is the
level X. The two components of the quadratic algebra are the real and
imaginary coefficient polynomials for a formal square root of minus one.
-/
noncomputable section
namespace WeightedHilbert.Algebraic
open Matrix Polynomial

abbrev Bi := Polynomial (Polynomial ℚ)
abbrev GaussianBi := QuadraticAlgebra Bi (-1) 0

def weightRat {n : ℕ} (i : Fin n) : ℚ :=
  1 / ((i.val : ℚ) + 1) + 1 / ((n : ℚ) - i.val)

def offsetRat {n : ℕ} (i j : Fin n) : ℚ := 1 / ((i.val : ℚ) - j.val)

/-- Adjoin the two vectors of ones and a scalar corner. -/
def bordered {R : Type} [One R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (d : R) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
  Matrix.fromBlocks A (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1)
    (Matrix.of fun _ _ => d)

def formalQ (n : ℕ) : Matrix (Fin n) (Fin n) GaussianBi :=
  diagonal (fun i => ⟨C X - X * C (C (weightRat i)), 0⟩) -
    Matrix.of (fun i j => ⟨0, C (C (offsetRat i j))⟩)

def formalBorder (n : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) GaussianBi :=
  bordered (formalQ n) ⟨C (C ((n:ℚ)+1)) * X, 0⟩

def D (n : ℕ) : Bi := (formalQ n).det.re

def P (n : ℕ) : Bi := (formalBorder n).det.re

/-- Specialize the level while keeping t indeterminate. -/
def P_special (n : ℕ) (x : ℂ) : Polynomial ℂ :=
  (P n).map (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) x)

def D_special (n : ℕ) (x : ℂ) : Polynomial ℂ :=
  (D n).map (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) x)

def core (n : ℕ) (t x : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun i => x - t * (endWeight n i : ℂ)) - Matrix.of (entry n)

def border (n : ℕ) (t x : ℂ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
  bordered (core n t x) (((n:ℂ)+1)*t)

end WeightedHilbert.Algebraic
