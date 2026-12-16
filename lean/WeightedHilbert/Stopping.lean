import WeightedHilbert.Identities

/-!
# Data for the two tests on a gap

Sections 6.2–6.4. A ray carries its own functions, independently of
the spacing ratio at which it will be used. Arguments `sb` and `tb`
always denote the opposite rays at the same sites as `s` and `t`.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Stopping

structure Ray where
  K : ℝ → ℝ
  R : ℝ → ℝ
  P : ℝ → ℝ
  T : ℝ
  ξ : ℝ

def ell (p : ℝ) : ℝ := 1 / p - 1

def F (a : ℝ) : ℝ := -Real.log (1 - Real.exp (-a))

def k (s : Ray) (p v : ℝ) : ℝ := s.K v - ell p * s.R v

def A (s : Ray) (p : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), F (k s p v) / v^2

def J (s sb : Ray) (y q : ℝ) : ℝ :=
  (∫ v in Ioi (0 : ℝ), s.K v / (1 + y * v)^2) +
  ∫ v in Ioo (0 : ℝ) (1 / (2*y)), k sb q v / (1 - y * v)^2

def B (s sb : Ray) (y q : ℝ) : ℝ :=
  y * J s sb y q + 1 / (1+y) * s.P (y / (1+y))

def w (p u : ℝ) : ℝ := p * u / (1 - (1-p) * u)

/-- The hypotheses used at a single ray with its actual ratio.
Only the positive half-line is relevant. No boundedness is required. -/
structure Good (s : Ray) (p : ℝ) : Prop where
  ratio : p ∈ Ioc (0 : ℝ) 1
  R_nonneg : ∀ v, 0 < v → 0 ≤ s.R v
  k_pos : ∀ v, 0 < v → 0 < k s p v
  P_pos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < s.P y
  K_int : IntegrableOn s.K (Ioi 0)
  R_meas : AEStronglyMeasurable s.R (volume.restrict (Ioi 0))
  A_int : IntegrableOn (fun v => F (k s p v) / v^2) (Ioi 0)
  ξ_nonneg : 0 ≤ s.ξ
  ξ_bound : s.ξ ≤ ∫ v in Ioi (0 : ℝ), s.R v / (max 1 v)^2

def First (s t tb : Ray) (p q : ℝ) : Prop :=
  A s p + p * B t tb q q ≤ s.T

def Tail (s t tb : Ray) (p q : ℝ) : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) 1, w p u ≤ 1/2 →
    (1-u) * B t tb (q*u) q ≤
      (1-w p u) * s.P (w p u) + s.ξ * ell p * w p u * (1-w p u)

def Slope (s : Ray) : Prop :=
  ∀ v z : ℝ, 0 ≤ v → v ≤ z → z ≤ 1 →
    (1-z) * s.P z - (1-v) * s.P v ≤ s.ξ * (z-v)

def Slide (s t tb : Ray) (p q : ℝ) : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) 1, w p u ≤ 1/2 →
    ∃ z ∈ Icc (w p u) u, (1-u) * B t tb (q*u) q ≤ (1-z) * s.P z

/-- The two directions at each gap. The functions `p` and `q` give
the ratios of the rightward and leftward rays, respectively. -/
structure Tests {n : ℕ} (x b : Fin n → ℝ) (c : ℝ) (r l : Fin n → Ray)
    (p q : Fin n → ℝ) : Prop where
  goodR : ∀ i, Good (r i) (p i)
  goodL : ∀ i, Good (l i) (q i)
  budget : ∀ i, (r i).T + (l i).T ≤ 2 * Real.pi * c
  rightEnd : ∀ i : Fin n, i.val + 1 = n → p i = 1 ∧ A (r i) 1 ≤ (r i).T
  leftEnd : ∀ i : Fin n, i.val = 0 → q i = 1 ∧ A (l i) 1 ≤ (l i).T
  next : ∀ i j : Fin n, i.val + 1 = j.val →
    p i = b i / (x j - x i) ∧ q j = b j / (x j - x i) ∧
    First (r i) (r j) (l j) (p i) (q j) ∧ Tail (r i) (r j) (l j) (p i) (q j) ∧
    First (l j) (l i) (r i) (q j) (p i) ∧ Tail (l j) (l i) (r i) (q j) (p i)

def Assignments (c : ℝ) : Prop :=
  ∀ (n : ℕ) (x b : Fin n → ℝ), StrictMono x → Nearest x b → ClosedGaps n x b →
    ∃ r l p q, Tests x b c r l p q

end WeightedHilbert.Stopping
