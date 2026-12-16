import WeightedHilbert.Tab

/-!
# Raw rows and the one-variable tests of Appendix D

The function `P` on the right of a comparison is the original piecewise
linear function. The left side uses the actual receiving profile, including
the possible modification through 1/1000.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Tab
open Strings Stopping

/-- Apply the modification only on a designated label-one row. -/
def liftP (on : Bool) (P : ℝ → ℝ) (z : ℝ) : ℝ :=
  if on = true ∧ z ∈ Icc (0 : ℝ) (1/1000) then D₀/(1-z) else P z

/-- The common boundary profiles with the same label-one modification. -/
def liftEnds (E : Ends) : Ends where
  Z j := liftP (decide (j = 1)) (E.Z j)
  M := E.M

/-- A row before the common scale change. The numbers `A` and `C` are
upper bounds for the two stopping integrals. -/
structure Row where
  K : ℝ → ℝ
  L : ℝ → ℝ
  P : ℝ → ℝ
  T : ℝ
  A : ℝ
  C : ℝ
  lifted : Bool

def Row.ray (s : Row) : Ray where
  K := s.K
  R v := (s.K v - s.L v) / ell ρ
  P := liftP s.lifted s.P
  T := s.T
  ξ := 0

/-- The right side of the chord formula with the exact endpoint integrals. -/
def Row.target (t tb : Row) : ℝ → ℝ → ℝ :=
  upper t.ray.P (passing t.K tb.K) (passing t.K tb.L)

/-- The two scalar inequalities after fixing the receiving ratio to one. -/
structure Front (P : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (h : ℝ) : Prop where
  low : ∀ y ∈ Ioo (0 : ℝ) 1, y ≤ 1/(1+h) →
    U y y ≤ P (w h y) / (1-(1-h)*y)
  high : ∀ y ∈ Ioo (0 : ℝ) 1, 1/(1+h) < y →
    2*(1-y)*U y y ≤ P (1/2)

/-- The three kinds of univariate comparison when the sending ratio is one.
For the last test the knot is strictly interior, as both endpoint formulas
are already tested by `edge`. -/
structure Back (knots : Set ℝ) (P : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (allow l h : ℝ) : Prop where
  first : ∀ y ∈ Ioc (0 : ℝ) 1, l ≤ y → y ≤ h → U y 1 ≤ allow
  edge : ∀ g, g = l ∨ g = h → ∀ y ∈ Ioc (0 : ℝ) (g/2), U y (y/g) ≤ P (y/g)
  knot : ∀ x ∈ knots, x ∈ Icc (0 : ℝ) (1/2) →
    ∀ y ∈ Ioc (0 : ℝ) 1, l*x < y → y < h*x → U y x ≤ P x

/-- Each point in the half interval lies on a closed affine piece whose
two endpoints are knots. This is the only information about the mesh
needed to reduce the variable `w` to finitely many choices. -/
def Pieces (knots : Set ℝ) (P : ℝ → ℝ) : Prop :=
  ∀ w ∈ Icc (0 : ℝ) (1/2), ∃ a ∈ knots, ∃ b ∈ knots,
    a ∈ Icc (0 : ℝ) w ∧ b ∈ Icc w (1/2) ∧
    ∃ c d : ℝ, ∀ z ∈ Icc a b, P z = c+d*z

/-- Common properties of a row profile and a boundary profile. -/
structure Profile (knots : Set ℝ) (P : ℝ → ℝ) : Prop where
  origin : P 0 = D₀
  pos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < P z
  mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → (1-y)*P y ≤ (1-x)*P x
  pieces : Pieces knots P

structure Row.Valid (s : Row) (knots : Set ℝ) : Prop where
  profile : Profile knots s.P
  pos : ∀ v, 0 < v → 0 < s.L v
  le : ∀ v, 0 < v → s.L v ≤ s.K v
  intK : IntegrableOn s.K (Ioi 0)
  intL : IntegrableOn s.L (Ioi 0)
  intA : IntegrableOn (fun v => F (s.K v) / v^2) (Ioi 0)
  intC : IntegrableOn (fun v => F (s.L v) / v^2) (Ioi 0)
  chargeK : charge s.K ≤ s.A
  chargeL : charge s.L ≤ s.C

structure EndValid (E : Ends) (knots : Set ℝ) : Prop where
  profile : ∀ a, Profile knots (E.Z a)
  M0 : E.M 0 = D₀
  Z0 : ∀ z ∈ Icc (0 : ℝ) 1, E.Z 0 z = D₀

/-- A raw end requires equality of the two step exponents and the correct
profile modification. Its reserve is tested against an upper cost bound. -/
structure EndRow (E : Ends) (a : Label) (s : Row) : Prop where
  equal : s.K = s.L
  lifted : s.lifted = decide (a = 1)
  profile : ∀ z ∈ Icc (0 : ℝ) 1, s.P z = E.Z a z
  reserve : E.M a ≤ s.T - s.A

/-- The fixed stopping comparison at an endpoint `p` of a ratio interval. -/
def Fixed (s : Row) (U : ℝ → ℝ → ℝ) (p : ℝ) : Prop :=
  (1-ell p / ell ρ)*s.A + (ell p / ell ρ)*s.C + p * U 1 1 ≤ s.T

structure Forward (s : Row) (U : ℝ → ℝ → ℝ) (l h : ℝ) : Prop where
  left : Fixed s U l
  right : Fixed s U h
  slide : Front s.P U h

/-- The sender's label is determined by the receiver's end label. -/
structure Incoming (knots : Set ℝ) (E : Ends) (a : Label) (U : ℝ → ℝ → ℝ) : Prop where
  zero : a = 0 → σ * U 1 1 ≤ E.M 1 ∧ Front (E.Z 1) U σ
  one : a = 1 → Back knots (E.Z 0) U (E.M 0) 0 σ
  two : a = 2 → ρ * U 1 1 ≤ E.M 3 ∧ Front (E.Z 3) U ρ
  three : a = 3 → Back knots (E.Z 2) U (E.M 2) σ ρ

end WeightedHilbert.Tab
