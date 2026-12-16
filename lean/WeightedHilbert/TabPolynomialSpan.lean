import Arithmetic.TabPolynomialCheck
import WeightedHilbert.TabPolynomialPoints

/-!
# Verifying that one formula applies on the entire interval

The search for the two knots is used only to propose indices. Their
adjacency and the images of both endpoints are checked independently.
The last knot can also be used twice for the constant extension.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab.D4
open Stopping

variable {a b : ℚ} {y z : ℝ} {X : List ℚ} {V : Array ℤ} {s : Span}

lemma get_value (V : Array ℤ) (i : ℕ) : V.toList[i]! = V[i]! := by
  simp only [getElem!_def,Array.getElem?_toList]

def Span.lineAt (s : Span) (V : Array ℤ) : ℝ → ℝ :=
  chord s.l s.r ((V[s.i]!:ℝ)/10^13) ((V[s.j]!:ℝ)/10^13)

lemma Span.interp (hs : s.fits X a b = true) (hv : lineCheck X V.toList = true)
    (hz : z ∈ Icc (a:ℝ) b) : line X V.toList z = s.lineAt V z := by
  rw [Span.fits,decide_eq_true_eq] at hs
  obtain ⟨hi,hl,ha,hb,h⟩ := hs
  have hleft := (Rat.cast_le.mpr ha).trans hz.1
  have hright := hz.2.trans (Rat.cast_le.mpr hb)
  unfold lineAt
  rcases h with ⟨hj,hj',hr⟩ | ⟨hj,hl',hr⟩
  · rw [hj] at hr hj'
    rw [hl] at hleft
    rw [hr] at hright
    rw [line_pair hv hj' ⟨hleft,hright⟩,get_value,get_value,hl,hr,hj]
  · have hx : (X[s.i]!:ℝ) = 1/2 := by rw [← hl,hl']; norm_num
    have hy : 1/2 ≤ z := by rw [hl'] at hleft; norm_num at hleft; exact hleft
    rw [line_flat hv hy,← hx,line_node hv hi,get_value,hj,hl',hr]
    norm_num [chord]
    ring

def srcReal (m : PolyMode) (y : ℝ) : ℝ :=
  match m with
  | .front g => w g y
  | .cap => 1/2
  | .edge g _ => y/g
  | .knot x _ => x
  | .plain _ => 0

def legal (m : PolyMode) : Prop :=
  match m with
  | .front g | .edge g _ => 0 < g
  | _ => True

lemma cast_src (m : PolyMode) (a : ℚ) : (src m a:ℝ) = srcReal m a := by
  cases m <;> simp [src,srcReal,w]

lemma denom_pos {g : ℝ} (hg : 0 < g) (hy : y ∈ Icc (0:ℝ) 1) :
    0 < 1-(1-g)*y := by
  rcases hy.1.eq_or_lt with he|hp
  · rw [← he]; norm_num
  nlinarith only [hy.2,mul_pos hg hp]

lemma src_mono {m : PolyMode} (hm : legal m)
    (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (hyz : y ≤ z) :
    srcReal m y ≤ srcReal m z := by
  cases m with
  | front g =>
    have hg : 0 < (g:ℝ) := Rat.cast_pos.mpr hm
    rw [srcReal,srcReal,w,w,div_le_div_iff₀ (denom_pos hg hy) (denom_pos hg hz)]
    nlinarith only [mul_le_mul_of_nonneg_left hyz hg.le]
  | edge g c => exact div_le_div_of_nonneg_right hyz (Rat.cast_pos.mpr hm).le
  | cap | knot | plain => exact le_rfl

lemma tgt_mono (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz : y ≤ z) : y/(1+y) ≤ z/(1+z) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hyz]

structure AdmissiblePoint (c : Cell) (y : ℝ) : Prop where
  ok : c.ok = true
  mem : y ∈ Icc (c.a:ℝ) c.b
  pos : 0 < y
  right : c.a = 1/999 → (c.a:ℝ) < y

namespace AdmissiblePoint

variable {c : Cell}

lemma bounds (h : AdmissiblePoint c y) :
    0 ≤ c.a ∧ c.a < c.b ∧ c.b ≤ 1 ∧ (c.b ≤ 1/999 ∨ 1/999 ≤ c.a) :=
  of_decide_eq_true h.ok

lemma unit (h : AdmissiblePoint c y) : y ∈ Ioc (0:ℝ) 1 :=
  ⟨h.pos,h.mem.2.trans (by exact_mod_cast h.bounds.2.2.1)⟩

lemma cast_width (h : AdmissiblePoint c y) : (c.a:ℝ) < c.b := Rat.cast_lt.mpr h.bounds.2.1

lemma source (h : AdmissiblePoint c y) {m : PolyMode} (hm : legal m) :
    srcReal m y ∈ Icc (src m c.a:ℝ) (src m c.b) := by
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨h.pos.le,h.unit.2⟩
  have ha : (c.a:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨Rat.cast_nonneg.mpr h.bounds.1,h.mem.1.trans hy.2⟩
  have hb : (c.b:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨hy.1.trans h.mem.2,by exact_mod_cast h.bounds.2.2.1⟩
  rw [cast_src,cast_src]
  exact ⟨src_mono hm ha hy h.mem.1,src_mono hm hy hb h.mem.2⟩

lemma target (h : AdmissiblePoint c y) : y/(1+y) ∈ Icc (tgt c.a:ℝ) (tgt c.b) := by
  simp only [tgt,Rat.cast_div,Rat.cast_add,Rat.cast_one]
  exact ⟨tgt_mono (Rat.cast_nonneg.mpr h.bounds.1) h.pos.le h.mem.1,
    tgt_mono h.pos.le (h.pos.le.trans h.mem.2) h.mem.2⟩

lemma cutoff (h : AdmissiblePoint c y) (hc : ¬ c.b ≤ 1/999) : 1/999 < y := by
  rcases (h.bounds.2.2.2.resolve_left hc).eq_or_lt with he | ht
  · have := h.right he.symm
    rw [← he] at this
    norm_num at this
    exact this
  · have hcast := (Rat.cast_lt (K := ℝ)).mpr ht
    simpa using hcast.trans_le h.mem.1

end AdmissiblePoint
end WeightedHilbert.Tab.D4
