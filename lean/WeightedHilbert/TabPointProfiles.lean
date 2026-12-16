import WeightedHilbert.TabPoint

/-!
# Domains to be covered by the polynomial tests

The internal forward comparison changes formula at the cap. The
entrance comparison can continue with the constant extension instead.
A label-one arrival needs only a single affine allowance on its full
range, since its opposite row has no dependence on the ratio.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab
open Strings

structure FrontPoints (P : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (g : ℚ) : Prop where
  low : ∀ y ∈ Ioo (0 : ℝ) 1, y ≤ 1/(1+(g:ℝ)) → Point P U 0 0 (.front g) y
  high : ∀ y ∈ Ioo (0 : ℝ) 1, 1/(1+(g:ℝ)) < y → Point P U 0 0 .cap y

structure BackPoints (X : List ℚ) (P : ℝ → ℝ) (U : ℝ → ℝ → ℝ)
    (d : ℝ) (l h : ℚ) (mix : Bool) : Prop where
  first : ∀ y ∈ Icc (l:ℝ) h, Point P U d 0 (.plain mix) y
  edge : ∀ g : ℚ, g = l ∨ g = h →
    ∀ y ∈ Ioc (0 : ℝ) ((g:ℝ)/2), Point P U 0 0 (.edge g mix) y
  knot : ∀ x ∈ X, ∀ y ∈ Ioo ((l:ℝ)*x) ((h:ℝ)*x), Point P U 0 0 (.knot x mix) y

def EnterPoints (P : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (g : ℚ) : Prop :=
  ∀ y ∈ Ioc (0 : ℝ) 1, Point P U 0 0 (.front g) y

def FlatPoints (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ y ∈ Ioc (0 : ℝ) σ, Point (fun _ => D₀) U D₀ (-100/10^13) (.plain false) y

end WeightedHilbert.Tab
