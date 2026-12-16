import WeightedHilbert.TabPointProfiles
import Arithmetic.TabPolynomialGroups

/-!
# The interface between polynomial verification and the table

The input consists of the endpoint bounds from the step integrals,
the checked interpolation data and the arrangement of adjacent pairs.
The conclusions are the five pointwise comparisons on their full domains.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab

structure D4Points (d : D4Input) (R : ℕ → Row) (rev : ℕ → ℕ) : Prop where
  front1 : ∀ i j, (i,j) ∈ d.groups.front1 → i < d.rows.size → j < d.rows.size →
    FrontPoints (R i).P ((R j).target (R (rev j))) 1
  frontη : ∀ i j, (i,j) ∈ d.groups.frontη → i < d.rows.size → j < d.rows.size →
    FrontPoints (R i).P ((R j).target (R (rev j))) (15/16)
  back1 : ∀ i j, (i,j) ∈ d.groups.back1 → i < d.rows.size → j < d.rows.size →
    BackPoints d.X (R i).P ((R j).target (R (rev j))) ((d.rows[i]!.allow:ℝ)/10^13) (23/32) 1 true
  backη : ∀ i j, (i,j) ∈ d.groups.backη → i < d.rows.size → j < d.rows.size →
    BackPoints d.X (R i).P ((R j).target (R (rev j))) ((d.rows[i]!.allow:ℝ)/10^13)
      (23/32) (15/16) true
  in0 : ∀ j ∈ d.groups.inward[0]!, j < d.rows.size →
    EnterPoints (line d.X d.Z[1]!.toList) ((R j).target (R (rev j))) (3/16)
  in1 : ∀ j ∈ d.groups.inward[1]!, j < d.rows.size →
    FlatPoints ((R j).target (R (rev j)))
  in2 : ∀ j ∈ d.groups.inward[2]!, j < d.rows.size →
    EnterPoints (line d.X d.Z[3]!.toList) ((R j).target (R (rev j))) (23/32)
  in3 : ∀ j ∈ d.groups.inward[3]!, j < d.rows.size →
    BackPoints d.X (line d.X d.Z[2]!.toList) ((R j).target (R (rev j)))
      ((d.M[2]!.num:ℝ)/10^13) (3/16) (23/32) false

structure D4Bridge (d : D4Input) (R : ℕ → Row) (rev : ℕ → ℕ) (Y : List ℚ)
    (J : ℚ → D4Values) : Prop where
  knots : ∀ x ∈ d.X, x ∈ Icc (0:ℚ) (1/2)
  rows : ∀ i < d.rows.size,
    lineCheck d.X d.rows[i]!.V.toList = true ∧
    (R i).P = line d.X d.rows[i]!.V.toList ∧ (R i).lifted = d.rows[i]!.lifted
  ends : ∀ z < 4, lineCheck d.X d.Z[z]!.toList = true
  pass : ∀ a b : ℚ, (a,b) ∈ Y.zip Y.tail → 0 ≤ a → a < b → b ≤ 1 →
    ∀ i < d.rows.size, ∀ y ∈ Icc (a:ℝ) b, y ∈ Ioc (0:ℝ) 1 →
      passing (R i).K (R (rev i)).K y ≤
        chord a b (((J a)[i]!.1:ℝ)/2^74) (((J b)[i]!.1:ℝ)/2^74) y ∧
      passing (R i).K (R (rev i)).L y ≤
        chord a b (((J a)[i]!.2:ℝ)/2^74) (((J b)[i]!.2:ℝ)/2^74) y

end WeightedHilbert.Tab
