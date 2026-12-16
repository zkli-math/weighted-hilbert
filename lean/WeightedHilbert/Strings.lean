import WeightedHilbert.StoppingSlide

/-!
# Local certificates for the strings

The common interface of Sections 7–9 is a profile and a number at each
of four labels. Both kinds of certificate prescribe the rays before the
ratios within a string are specified. Sites are numbered from zero.
Gap numbers start at one, so the gap from `i` to `j` has number `j.val`.
-/
noncomputable section
open Set
namespace WeightedHilbert.Strings
open Stopping

def σ : ℝ := 3/16
def ρ : ℝ := 23/32
def η : ℝ := 15/16

abbrev Label := Fin 4

def Small (a : Label) : Prop := a = 1 ∨ a = 3

/-- The two shared quantities for every end label, after scaling. -/
structure Ends where
  Z : Label → ℝ → ℝ
  M : Label → ℝ

structure Common (E : Ends) (D : ℝ) : Prop where
  D_pos : 0 < D
  M0 : E.M 0 = D
  Z0 : ∀ z ∈ Icc (0 : ℝ) 1, E.Z 0 z = D

/-- The cut ranges, with sender `a` and receiver `b`. Ratios at zero
are excluded. The closed upper thresholds permit stronger table tests. -/
def Across (a b : Label) (p q : ℝ) : Prop :=
  (a = 0 ∧ b = 1 ∧ p = 1 ∧ q ∈ Ioc (0 : ℝ) σ) ∨
  (a = 1 ∧ b = 0 ∧ q = 1 ∧ p ∈ Ioc (0 : ℝ) σ) ∨
  (a = 2 ∧ b = 3 ∧ p = 1 ∧ q ∈ Icc σ ρ) ∨
  (a = 3 ∧ b = 2 ∧ q = 1 ∧ p ∈ Icc σ ρ)

/-- The conditions on an outward ray at an end of the string. -/
structure Outward (E : Ends) (a : Label) (s : Ray) : Prop where
  R_zero : s.R = 0
  ξ_zero : s.ξ = 0
  profile : ∀ z ∈ Icc (0 : ℝ) 1, s.P z = E.Z a z
  reserve : E.M a ≤ s.T - A s 1

/-- Entry into a string at label `b`, with inward ray `t` and outward ray `tb`. -/
def Entry (E : Ends) (b : Label) (t tb : Ray) : Prop :=
  ∀ a p q, Across a b p q →
    p * B t tb q q ≤ E.M a ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, w p u ≤ 1/2 →
      ∃ z ∈ Icc (w p u) u, (1-u)*B t tb (q*u) q ≤ (1-z)*E.Z a z

/-- The two regular entrance estimates in Section 8.4. -/
def RegularEntry (E : Ends) (t tb : Ray) : Prop :=
  σ * B t tb 1 1 ≤ E.M 1 ∧
    ∀ y ∈ Ioc (0 : ℝ) 1, (1-(1-σ)*y) * B t tb y 1 ≤ E.Z 1 (w σ y)

/-- The rightward list on a regular string. The leftward ray at `i`
is given by the same list at `i.rev`. -/
structure RegularRows (E : Ends) (c : ℝ) {n : ℕ} (r : Fin n → Ray) : Prop where
  good : ∀ i p, p ∈ Icc η 1 → Good (r i) p
  slope : ∀ i, Slope (r i)
  budget : ∀ i, (r i).T + (r i.rev).T ≤ 2 * Real.pi * c
  last : ∀ i : Fin n, i.val + 1 = n → Outward E 0 (r i)
  entry : ∀ i : Fin n, i.val = 0 → RegularEntry E (r i) (r i.rev)
  next : ∀ i j : Fin n, i.val + 1 = j.val →
    ∀ p q, p ∈ Icc η 1 → q ∈ Icc η 1 →
      First (r i) (r j) (r j.rev) p q ∧ Slide (r i) (r j) (r j.rev) p q

def RegularCertificate (E : Ends) (c : ℝ) : Prop :=
  ∀ n : ℕ, 33 ≤ n → n ≤ 55 → ∃ r : Fin n → Ray, RegularRows E c r

/-- Internal gap ratios that a particular table comparison must cover.
An odd label forces the ratio at its incident internal gap to one. -/
structure Internal {n : ℕ} (a b : Label) (g : ℕ) (i j : Fin n) (p q : ℝ) : Prop where
  left : p ∈ Icc ρ 1
  right : q ∈ Icc ρ 1
  one : p = 1 ∨ q = 1
  marked : g = j.val → min p q ≤ η
  first : i.val = 0 → Small a → p = 1
  last : j.val + 1 = n → Small b → q = 1

/-- A list of tabulated rays in both directions, indexed by the physical site. -/
structure TableRows (E : Ends) (c : ℝ) {n : ℕ} (a b : Label) (g : ℕ)
    (r l : Fin n → Ray) : Prop where
  goodR : ∀ i p, p ∈ Icc ρ 1 → Good (r i) p
  goodL : ∀ i p, p ∈ Icc ρ 1 → Good (l i) p
  slopeR : ∀ i, Slope (r i)
  slopeL : ∀ i, Slope (l i)
  budget : ∀ i, (r i).T + (l i).T ≤ 2 * Real.pi * c
  left : ∀ i : Fin n, i.val = 0 → Outward E a (l i) ∧ Entry E a (r i) (l i)
  right : ∀ i : Fin n, i.val + 1 = n → Outward E b (r i) ∧ Entry E b (l i) (r i)
  next : ∀ i j : Fin n, i.val + 1 = j.val →
    ∀ p q, Internal a b g i j p q →
      First (r i) (r j) (l j) p q ∧ Slide (r i) (r j) (l j) p q ∧
      First (l j) (l i) (r i) q p ∧ Slide (l j) (l i) (r i) q p

/-- Exactly the length and label cases in which a small gap must be marked. -/
def Candidate (n : ℕ) (a b : Label) : Prop :=
  a = 0 ∧ b = 0 ∧ 33 ≤ n ∧ n ≤ 55

def ValidMark (n : ℕ) (a b : Label) (g : ℕ) : Prop :=
  (Candidate n a b ∧ 1 ≤ g ∧ g < n) ∨ (¬ Candidate n a b ∧ g = 0)

/-- At length 62 the sites in positions 31 and 32 have the same two rays. -/
def Repeats {n : ℕ} (r l : Fin n → Ray) : Prop :=
  n = 62 → ∀ i j : Fin n, i.val = 30 → j.val = 31 → r i = r j ∧ l i = l j

/-- The finite table obligation with all the ratios still quantified.
The number of rows prescribed on a string is its length. -/
def TableCertificate (E : Ends) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : Label) (g : ℕ), 1 ≤ n → n ≤ 62 →
    (n = 1 → ¬(Small a ∧ Small b)) → ValidMark n a b g →
      ∃ r l : Fin n → Ray, TableRows E c a b g r l ∧ Repeats r l

end WeightedHilbert.Strings
