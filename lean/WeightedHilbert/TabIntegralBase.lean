import WeightedHilbert.Tab

/-! Endpoint interpolation in Appendix D.4. -/
noncomputable section
namespace WeightedHilbert.Tab

/-- The line through (l,a) and (r,b), evaluated at y. -/
def chord (l r a b y : ℝ) : ℝ := ((r-y)*a+(y-l)*b)/(r-l)

end WeightedHilbert.Tab
