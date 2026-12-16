import WeightedHilbert.RegularDeriv
import WeightedHilbert.RegularChanges

/-!
# Backward propagation of values and derivatives

The stored price is P minus its terminal value D. Its derivative is the
derivative of P. The same update at the first site gives the entrance cost.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

variable {n : ℕ}

def nextArg (y : ℝ) : ℝ := y / (1+y)
def weight (y : ℝ) : ℝ := 1 / (1+y)
def offsetStep (D y J z : ℝ) : ℝ := y * (J - D * weight y) + z * weight y
def slopeStep (D y H z d : ℝ) : ℝ :=
  H - (D + z) * weight y * weight y + d * weight y * weight y * weight y

def entry (m : Fin n → ℝ) (D : ℝ) (i : Fin n) (y : ℝ) :=
  B (ray m D i) (ray m D i.rev) y 1

lemma entry_formula (m : Fin n → ℝ) (D : ℝ) (i : Fin n) (y : ℝ) :
    entry m D i y = y * J₀ m i y + weight y * P m D i (nextArg y) := by
  rw [entry, B, J_one]
  rfl

lemma entry_offset (m : Fin n → ℝ) (D : ℝ) (i : Fin n) {y : ℝ} (hy : 0 ≤ y) :
    entry m D i y - D = offsetStep D y (J₀ m i y) (P m D i (nextArg y) - D) := by
  rw [entry_formula, offsetStep, weight]
  field_simp
  ring

lemma entry_derivative {v : Fin n → ℂ} (hmax : IsPhaseMax (grid n) 1 v)
    (hm : ∀ i, 0 < mass v i) {D : ℝ} {i : Fin n} {y d : ℝ}
    (hy : 0 < y) (hne : y ∉ breaks n)
    (hd : HasDerivAt (P (mass v) D i) d (nextArg y)) :
    HasDerivAt (entry (mass v) D i)
      (slopeStep D y (E (mass v) i y) (P (mass v) D i (nextArg y) - D) d) y := by
  have hne' : (1 : ℝ) + y ≠ 0 := by positivity
  have hw := (hasDerivAt_const y (1 : ℝ)).fun_div ((hasDerivAt_id' y).const_add 1) hne'
  have ha := (hasDerivAt_id' y).fun_div ((hasDerivAt_id' y).const_add 1) hne'
  have hh := (yJ_deriv hmax hm i hy hne).fun_add (hw.fun_mul (hd.comp y ha))
  have he : (entry (mass v) D i) =
      fun t => t * J₀ (mass v) i t + weight t * P (mass v) D i (nextArg t) :=
    funext (entry_formula _ _ _)
  rw [he]
  convert hh using 1
  simp only [slopeStep, Function.comp_apply, weight, nextArg]
  field_simp
  ring

lemma next_mem {y : ℝ} (hy : 0 < y) : nextArg y ∈ Ioo (0:ℝ) 1 := by
  unfold nextArg
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma next_mono {l r : ℝ} (hl : 0 ≤ l) (hr : l < r) : nextArg l < nextArg r := by
  unfold nextArg
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  linarith

/-- Price and cost agree in a neighborhood at every positive argument. -/
lemma price_near (m : Fin n → ℝ) (D : ℝ) {i j : Fin n}
    (hij : i.val + 1 = j.val) {y : ℝ} (hy : 0 < y) :
    P m D i =ᶠ[𝓝 y] entry m D j := by
  filter_upwards [lt_mem_nhds hy] with t ht
  exact P_next m D hij ht

def pullback (s : Finset ℝ) : Finset ℝ := s.image (fun z => z / (1-z))

lemma outside_pullback {s : Finset ℝ} {y : ℝ} (hy : 0 < y) (h : y ∉ pullback s) :
    nextArg y ∉ s := by
  intro h'
  apply h
  refine Finset.mem_image.mpr ⟨nextArg y, h', ?_⟩
  have hh := (next_mem hy).2
  rw [div_eq_iff (sub_pos.mpr hh).ne']
  unfold nextArg
  field_simp
  ring

end WeightedHilbert.RegularGrid
