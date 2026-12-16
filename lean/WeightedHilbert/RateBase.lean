import WeightedHilbert.Rounds

/-!
# Quantitative estimates on the approach to the optimum

One interface for the placement of the copies, their inequalities,
and one round of insertions. Size parameters are dyadic.
-/
noncomputable section
open Metric MeasureTheory Filter
namespace WeightedHilbert.Rate
open Insertion

def R (k : ℕ) : ℝ := 2^k
def width (k : ℕ) : ℝ := (R k)^9
def gain (k : ℕ) : ℝ := (k:ℝ) / R k

theorem R_pos (k : ℕ) : 0 < R k := by unfold R; positivity
theorem width_pos (k : ℕ) : 0 < width k := pow_pos (R_pos k) _
theorem gain_pos {k : ℕ} (hk : 0 < k) : 0 < gain k := by
  exact div_pos (by positivity) (R_pos k)

variable {I : Type}

def mid (n : ℕ) (j : Fin n) : ℝ := grid n j - ((n:ℝ)+1)/2
def sites (t r : I → ℝ) (n : ℕ) (i : I × Fin n) : ℝ :=
  t i.1 + r i.1 * mid n i.2
def radii (r : I → ℝ) (n : ℕ) (i : I × Fin n) : ℝ := r i.1
def len (r : I → ℝ) (n : ℕ) (A : I) : ℝ := ((n:ℝ)+1) * r A
def region (t r : I → ℝ) (n : ℕ) (A : I) : Set ℝ :=
  Set.Ioo (t A - len r n A / 2) (t A + len r n A / 2)
def charge (t r : I → ℝ) (n : ℕ) (A : I) (z : ℝ) : ℝ :=
  len r n A / ((z - t A)^2 - (len r n A / 2)^2)

structure Placed [Fintype I] [DecidableEq I] (k : ℕ) (C ε : ℝ)
    (t r : I → ℝ) : Prop where
  center : ∀ i, |t i| ≤ width k / 4
  scale : ∀ i, 1 ≤ r i ∧ r i ≤ R k
  sep : ∀ i j, i ≠ j → 1000 * max (r i) (r j) ≤ |t i - t j|
  card : (Fintype.card I : ℝ) ≤ C * width k
  lower : gain k * width k ≤ C * ∑ i, r i
  upper : ∑ i, r i ≤ C * (gain k * width k)
  small : ∀ i, ∑ j ∈ Finset.univ.erase i, r j / |t i - t j| ≤ ε
  fourth : ∀ i, ∑ j ∈ Finset.univ.erase i,
    r i * (r j)^3 / |t i - t j|^4 ≤ C / (R k)^4

def Placement : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (t r : I → ℝ), Placed k C ε t r

def wt (X : State) : ℝ := weight X.family.b X.family.m
def deficit (a μ : ℝ) (X : State) : ℝ := -Insertion.F X μ a
def size (X : State) : ℝ := (Fintype.card X.I : ℝ)

structure Packet (a μ C : ℝ) (k : ℕ) (up : Bool) (Y : State) : Prop where
  inside : occupied Y.family.x Y.family.b ⊆ closedBall 0 (width k)
  card : size Y ≤ C * width k
  pos : 0 < wt Y
  lower : gain k * width k ≤ C * wt Y
  upper : wt Y ≤ C * (gain k * width k)
  length : spanLength Y.family.x Y.family.b ≤ C * wt Y
  rise : up = true → wt Y ≤ C * ((∫ z in closedBall 0 (width k), Y.family.balance 0 z) -
    spanLength Y.family.x Y.family.b)
  fall : up = false → wt Y ≤ C * (spanLength Y.family.x Y.family.b - Y.V)
  cost : μ * wt Y - C / (R k)^4 * wt Y ≤
    ∫ z in closedBall 0 (width k), Y.family.score a 1 1 z

def Packets (a μ : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k in atTop, ∀ up : Bool, ∃ Y : State, Packet a μ C k up Y

structure Step (a μ C : ℝ) (k m : ℕ) (up : Bool) (X Y : State) : Prop where
  lower : gain k * X.V ≤ C * (wt Y - wt X)
  upper : wt Y - wt X ≤ C * (gain k * X.V)
  rise : up = true → wt Y - wt X ≤ C * (Y.V - X.V)
  fall : up = false → wt Y - wt X ≤ C * (X.V - Y.V)
  change : |Y.V - X.V| ≤ C * (wt Y - wt X)
  cost : deficit a μ Y - deficit a μ X ≤ C / (R k)^4 * (wt Y - wt X)
  count : size Y ≤ (R m)^100 * size X

def Steps (a μ : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k in atTop, ∀ m : ℕ, k ≤ m → ∀ (up : Bool) (X : State),
    0 < wt X → wt X / (R m)^4 < X.V → ∃ Y : State, Step a μ C k m up X Y

def Examples (μ : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m in atTop, ∃ X : State, 0 < wt X ∧
    size X ≤ Real.exp (C * R m) ∧
    μ * wt X - energy X.family.x X.family.m 0 ≤ C / (R m)^4 * wt X

end WeightedHilbert.Rate
