import WeightedHilbert.TabPolynomialEval

/-!
# Evaluation of the whole-interval polynomial

Use λ=(b-y)/(b-a) and μ=(y-a)/(b-a). These coordinates give the
same polynomial as multiplying by (1+X) to the requisite degree
after substituting y=(a+bX)/(1+X). They also include the right endpoint.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab
open Strings Stopping

/-- The sending chord, or the constant extension represented by equal
values at two different knots. -/
def PolyPiece.source (p : PolyPiece) (x : PolyData) : ℝ → ℝ :=
  chord p.s p.t ((x.p0:ℝ)/10^13) ((x.p1:ℝ)/10^13)

/-- On a single interval the target term is a chord divided by 1+y
plus a possible constant. The last two equalities specify the upper
chords for J at 1 and ρ. Only pointwise equalities are needed. -/
structure PolyAt (p : PolyPiece) (x : PolyData) (P C₁ Cρ : ℝ → ℝ) (y : ℝ) : Prop where
  width : (p.a:ℝ) < p.b
  pos : 0 ≤ y
  mem : y ∈ Icc (p.a:ℝ) p.b
  target : P (y/(1+y))/(1+y) =
    chord p.u p.v ((x.b0:ℝ)/10^13) ((x.b1:ℝ)/10^13) (y/(1+y))/(1+y) + (x.d:ℝ)/10^13
  one : C₁ y = chord p.a p.b ((x.j0:ℝ)/2^74) ((x.j1:ℝ)/2^74) y
  rho : Cρ y = chord p.a p.b ((x.k0:ℝ)/2^74) ((x.k1:ℝ)/2^74) y

namespace Poly

def arg (m : PolyMode) (y : ℝ) : ℝ :=
  match m with
  | .front _ => y
  | .cap => y
  | .edge g mix => if mix then y/g else y
  | .knot t mix => if mix then t else y
  | .plain mix => if mix then 1 else y

structure Coordinates (p : PolyPiece) (y a b : ℝ) : Prop where
  unit : a+b=1
  coord : (p.a:ℝ)*a + (p.b:ℝ)*b = y

variable {p : PolyPiece} {a b y : ℝ}

lemma value_scale (c : ℚ) (u : Lin) (a b : ℝ) :
    value (u.scale c) a b = c * value u a b := by
  simp only [value,Lin.scale,Rat.cast_mul]
  ring

lemma value_add (u v : Lin) (a b : ℝ) :
    value (u.add v) a b = value u a b + value v a b := by
  simp only [value,Lin.add,Rat.cast_add]
  ring

lemma value_sub (u v : Lin) (a b : ℝ) :
    value (u.sub v) a b = value u a b - value v a b := by
  simp only [value,Lin.sub,Rat.cast_sub]
  ring

lemma value_div (u : Lin) (c : ℚ) (a b : ℝ) :
    value (u.div c) a b = value u a b / c := by
  simp only [value,Lin.div,Rat.cast_div]
  ring

lemma value_L (a b : ℝ) : value L a b = a := by simp [value,L]
lemma value_R (a b : ℝ) : value R a b = b := by simp [value,R]
lemma value_zero (a b : ℝ) : value ⟨0,0⟩ a b = 0 := by simp [value]

lemma Coordinates.V_eq (h : Coordinates p y a b) : value V a b = 1 := by
  simpa [value,V] using h.unit

lemma Coordinates.Y_eq (h : Coordinates p y a b) : value (Y p) a b = y := h.coord

lemma Coordinates.T_eq (h : Coordinates p y a b) : value (T p) a b = 1+y := by
  rw [T,value_add,h.V_eq,h.Y_eq]

lemma Coordinates.pad_eq (h : Coordinates p y a b) (m : PolyMode) :
    factors a b (pad m) = 1 := by
  cases m <;> simp [pad,factors,h.V_eq]

lemma Coordinates.mix_eq (h : Coordinates p y a b) (m : PolyMode) :
    value (mix p m) a b = (arg m y-y) / ell ρ := by
  cases m with
  | front g => simp [mix,arg,value_zero]
  | cap => simp [mix,arg,value_zero]
  | edge g c | knot g c =>
    cases c <;> simp [mix,arg,value_zero,value_div,value_sub,value_scale,h.Y_eq,h.V_eq,ell,ρ]
  | plain c =>
    cases c <;> simp [mix,arg,value_zero,value_div,value_sub,h.Y_eq,h.V_eq,ell,ρ]

def sendPrice (p : PolyPiece) (m : PolyMode) (x : PolyData) (a b : ℝ) : ℝ :=
  value (send p m).1 a b * ((x.p0:ℝ)/10^13) +
  value (send p m).2 a b * ((x.p1:ℝ)/10^13)

def receive (p : PolyPiece) (x : PolyData) (a b y z : ℝ) : ℝ :=
  ((p.v:ℝ)*(1+y)-y)/(p.v-p.u) * ((x.b0:ℝ)/10^13) +
  (y-(p.u:ℝ)*(1+y))/(p.v-p.u) * ((x.b1:ℝ)/10^13) +
  (1+y)^2 * ((x.d:ℝ)/10^13 +
    (y-z)*(a*((x.j0:ℝ)/2^74)+b*((x.j1:ℝ)/2^74)) +
    z*(a*((x.k0:ℝ)/2^74)+b*((x.k1:ℝ)/2^74)))

/-- Evaluation of all nine columns at a normalized pair of coordinates. -/
lemma Coordinates.formula (h : Coordinates p y a b) (m : PolyMode) (x : PolyData) :
    linear ((columns p m).map (eval a b)) x =
      (1+y)^2 * sendPrice p m x a b -
      factors a b (extra p m) * receive p x a b y (value (mix p m) a b) := by
  obtain ⟨s₀,s₁,hs⟩ : ∃ s₀ s₁, send p m = (s₀,s₁) := ⟨_,_,rfl⟩
  simp only [columns,hs,linear,PolyVec.map,eval_expand,factors,value_div,
    value_sub,value_scale,h.V_eq,h.T_eq,h.Y_eq,h.pad_eq,value_L,value_R,sendPrice,receive]
  push_cast
  ring

lemma chord_eq (a b s t x : ℝ) :
    chord a b s t x = (b-x)/(b-a)*s + (x-a)/(b-a)*t := by
  unfold chord
  ring

lemma receiving_chord (u v f g y : ℝ) (hy : 0 ≤ y) :
    (v*(1+y)-y)/(v-u)*f + (y-u*(1+y))/(v-u)*g =
      (1+y)^2 * (chord u v f g (y/(1+y))/(1+y)) := by
  have ht : 0 < 1+y := by positivity
  rw [chord_eq]
  field_simp

def left (p : PolyPiece) (y : ℝ) : ℝ := (p.b-y)/(p.b-p.a)
def right (p : PolyPiece) (y : ℝ) : ℝ := (y-p.a)/(p.b-p.a)

lemma coords (p : PolyPiece) (y : ℝ) (hw : (p.a:ℝ)<p.b) :
    Coordinates p y (left p y) (right p y) := by
  have hd := sub_pos.mpr hw
  constructor <;> unfold left right <;> field_simp <;> ring

end Poly
open Poly

variable {p : PolyPiece} {x : PolyData} {P C₁ Cρ : ℝ → ℝ} {y : ℝ}

lemma PolyAt.receive_eq (h : PolyAt p x P C₁ Cρ y) (m : PolyMode) :
    receive p x (left p y) (right p y) y ((arg m y-y)/ell ρ) =
      (1+y)^2 * upper P C₁ Cρ y (arg m y) := by
  rw [receive,receiving_chord _ _ _ _ _ h.pos,upper,h.target,h.one,h.rho,
    chord_eq (p.a:ℝ) (p.b:ℝ),chord_eq (p.a:ℝ) (p.b:ℝ)]
  unfold left right
  ring

lemma PolyAt.bound (h : PolyAt p x P C₁ Cρ y) {m : PolyMode}
    (hc : polyCheck (polyForms p m) x = true) :
    factors (left p y) (right p y) (extra p m) * upper P C₁ Cρ y (arg m y) ≤
      sendPrice p m x (left p y) (right p y) := by
  have hd := (sub_pos.mpr h.width).le
  have ha : 0 ≤ left p y := div_nonneg (sub_nonneg.mpr h.mem.2) hd
  have hb : 0 ≤ right p y := div_nonneg (sub_nonneg.mpr h.mem.1) hd
  have hh := coords p y h.width
  have hn := checked hc ha hb
  rw [hh.formula,hh.mix_eq,h.receive_eq,sub_nonneg,mul_left_comm] at hn
  have hy := h.pos
  exact (mul_le_mul_iff_right₀ (show 0 < (1+y)^2 by positivity)).mp hn

end WeightedHilbert.Tab
