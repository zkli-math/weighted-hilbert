import WeightedHilbert.TabPolynomialReal

/-!
# The five comparisons of Appendix D.4

Each successful list of integer tests proves the stated inequality at
every point of the closed piece at which the indicated formulas apply.
The data can differ on opposite sides of the jump.
-/
noncomputable section
namespace WeightedHilbert.Tab
open Stopping Poly

variable {p : PolyPiece} {x : PolyData} {P C₁ Cρ : ℝ → ℝ} {y : ℝ}

lemma Poly.scale_chord (s t f g d r : ℝ) (hd : 0 < d) :
    (t*d-r)/(t-s)*f + (r-s*d)/(t-s)*g = d * chord s t f g (r/d) := by
  rw [chord_eq]
  field_simp

/-- The forward comparison before capping the sending argument. -/
theorem PolyAt.front (h : PolyAt p x P C₁ Cρ y) {g : ℚ}
    (hc : polyCheck (polyForms p (.front g)) x = true)
    (hg : 0 < 1-(1-(g:ℝ))*y) :
    upper P C₁ Cρ y y ≤ p.source x (w g y) / (1-(1-(g:ℝ))*y) := by
  have hh := coords p y h.width
  have hb := h.bound hc
  simp only [arg,extra,factors,value_sub,value_scale,hh.V_eq,hh.Y_eq,sendPrice,
    send,value_div,Rat.cast_sub,Rat.cast_one,mul_one] at hb
  rw [scale_chord _ _ _ _ _ _ hg,mul_assoc] at hb
  rw [le_div_iff₀ hg,mul_comm]
  exact (mul_le_mul_iff_right₀ hg).mp hb

/-- The comparison after the sending argument reaches one half. -/
theorem PolyAt.cap (h : PolyAt p x P C₁ Cρ y)
    (hc : polyCheck (polyForms p .cap) x = true) :
    2*(1-y)*upper P C₁ Cρ y y ≤ p.source x (1/2) := by
  have hh := coords p y h.width
  simpa only [arg,extra,factors,value_sub,value_scale,hh.V_eq,hh.Y_eq,sendPrice,
    send,value_div,Rat.cast_sub,Rat.cast_ofNat,mul_one,PolyPiece.source,chord_eq] using h.bound hc

/-- A moving endpoint in the backward comparison. At a cut the two
chords coincide, so it suffices to test the unmixed expression. -/
theorem PolyAt.edge (h : PolyAt p x P C₁ Cρ y) {g : ℚ} {mix : Bool}
    (hc : polyCheck (polyForms p (.edge g mix)) x = true) :
    upper P C₁ Cρ y (if mix then y/g else y) ≤ p.source x (y/g) := by
  have hh := coords p y h.width
  simpa only [arg,extra,factors,value_sub,value_scale,hh.V_eq,hh.Y_eq,sendPrice,
    send,value_div,Rat.cast_sub,mul_one,one_mul,PolyPiece.source,chord_eq] using h.bound hc

/-- A fixed knot between the two moving endpoints. -/
theorem PolyAt.knot (h : PolyAt p x P C₁ Cρ y) {t : ℚ} {mix : Bool}
    (hc : polyCheck (polyForms p (.knot t mix)) x = true) :
    upper P C₁ Cρ y (if mix then (t:ℝ) else y) ≤ p.source x t := by
  have hh := coords p y h.width
  simpa only [arg,extra,factors,value_sub,value_scale,hh.V_eq,sendPrice,
    send,value_div,Rat.cast_sub,mul_one,one_mul,PolyPiece.source,chord_eq] using h.bound hc

/-- An affine allowance, including the case of a constant allowance. -/
theorem PolyAt.plain (h : PolyAt p x P C₁ Cρ y) {mix : Bool}
    (hc : polyCheck (polyForms p (.plain mix)) x = true) :
    upper P C₁ Cρ y (if mix then 1 else y) ≤ (x.p0:ℝ)/10^13 + y*((x.p1:ℝ)/10^13) := by
  have hh := coords p y h.width
  simpa only [arg,extra,factors,hh.V_eq,hh.Y_eq,sendPrice,send,one_mul] using h.bound hc

end WeightedHilbert.Tab
