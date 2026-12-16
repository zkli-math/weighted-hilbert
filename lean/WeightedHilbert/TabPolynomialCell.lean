import WeightedHilbert.TabPolynomial
import WeightedHilbert.TabPolynomialSpan

/-!
# From a successful array test to a pointwise comparison

The data used in one integer test are identified with the two adjacent
knot values, the optional raised constant and the four bounds for J.
The permitted range of the mixing coefficient is checked separately.
-/
noncomputable section
open Set
namespace WeightedHilbert.Tab.D4
open Strings Stopping

def Cell.one (c : Cell) (j : ℕ) : ℝ → ℝ :=
  chord c.a c.b ((c.A[j]!.1:ℝ)/2^74) ((c.B[j]!.1:ℝ)/2^74)

def Cell.rho (c : Cell) (j : ℕ) : ℝ → ℝ :=
  chord c.a c.b ((c.A[j]!.2:ℝ)/2^74) ((c.B[j]!.2:ℝ)/2^74)

structure Sender (d : D4Input) (u : Job) (P : ℝ → ℝ) : Prop where
  ok : lineCheck d.X u.V.toList = true
  line : P = Tab.line d.X u.V.toList

structure Receiver (d : D4Input) (c : Cell) (j : ℕ) (r rb : Row) (y : ℝ) : Prop where
  ok : lineCheck d.X d.rows[j]!.V.toList = true
  line : r.P = Tab.line d.X d.rows[j]!.V.toList
  lifted : r.lifted = d.rows[j]!.lifted
  one : Tab.passing r.K rb.K y ≤ c.one j y
  rho : Tab.passing r.K rb.L y ≤ c.rho j y

def Allowed (m : PolyMode) (y : ℝ) : Prop :=
  y ≤ Poly.arg m y ∧ ρ * Poly.arg m y ≤ y

variable {d : D4Input} {c : Cell} {u : Job} {s t : Span} {y : ℝ} {r rb : Row}
  {P : ℝ → ℝ} {m : PolyMode}

lemma raised_value {w : D4Row} (h : AdmissiblePoint c y)
    (ht : t.fits d.X (tgt c.a) (tgt c.b) = true) (hv : lineCheck d.X w.V.toList = true) :
    let raised := decide (c.b ≤ 1/999) && w.lifted
    liftP w.lifted (line d.X w.V.toList) (y/(1+y))/(1+y) =
      chord t.l t.r (((if raised then 0 else w.V[t.i]! : ℤ):ℝ)/10^13)
        (((if raised then 0 else w.V[t.j]! : ℤ):ℝ)/10^13) (y/(1+y))/(1+y) +
      (((if raised then 60600957202895 else 0 : ℤ):ℝ)/10^13) := by
  dsimp only
  by_cases hr : (decide (c.b ≤ 1/999) && w.lifted) = true
  · rw [if_pos hr,if_pos hr,if_pos hr]
    rw [Bool.and_eq_true,decide_eq_true_eq] at hr
    have hb := (Rat.cast_le (K:=ℝ)).mpr hr.1
    have he : y ≤ 1/999 := by simpa using h.mem.2.trans hb
    rw [hr.2,liftP_left _ h.pos.le he]
    norm_num [D₀,chord]
  · have hb (hw : w.lifted = true) : 1/999 < y := by
      refine h.cutoff fun hle => hr ?_
      exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hle,hw⟩
    rw [if_neg hr,if_neg hr,if_neg hr,liftP_right _ hb,Span.interp ht hv h.target,
      Int.cast_zero,zero_div,add_zero]
    rfl

lemma Receiver.at_point (hr : Receiver d c u.index r rb y) (h : AdmissiblePoint c y)
    (ht : t.fits d.X (tgt c.a) (tgt c.b) = true) (s : Span) (plain : Bool) :
    PolyAt (piece c s t) (data d c s t plain (decide (c.b ≤ 1/999)) u)
      r.ray.P (c.one u.index) (c.rho u.index) y := by
  refine ⟨h.cast_width,h.pos.le,h.mem,?_,rfl,rfl⟩
  simp only [Row.ray,hr.lifted,hr.line]
  exact raised_value h ht hr.ok

lemma Sender.source_eq (hs : Sender d u P) (h : AdmissiblePoint c y)
    (hfit : s.fits d.X (src m c.a) (src m c.b) = true) (hm : legal m)
    (t : Span) (hf : first m = false) :
    P (srcReal m y) =
      (piece c s t).source (data d c s t (first m) (decide (c.b ≤ 1/999)) u) (srcReal m y) := by
  rw [hs.line,Span.interp hfit hs.ok (h.source hm),hf]
  rfl

def pay (m : PolyMode) (p : ℤ) : ℝ := if first m then (p:ℝ)/10^13 else 0

/-- An individual comparison in a checked group of any size. -/
theorem test_point {α : Type} {jobs : Array α} {f : α → Job} {i : α}
    (htest : test d c jobs f m = true) (hi : i ∈ jobs) (h : AdmissiblePoint c y)
    (hs : Sender d (f i) P) (hr : Receiver d c (f i).index r rb y)
    (hm : legal m) (hz : Allowed m y) :
    Point P (r.target rb) (pay m (f i).d) (pay m (f i).e) m y := by
  let s := Span.pick d.X (src m c.a)
  let t := Span.pick d.X (tgt c.a)
  simp only [test,Bool.and_eq_true] at htest
  obtain ⟨⟨hfit,hfit'⟩,hall⟩ := htest
  have hc := Array.all_eq_true_iff_forall_mem.mp hall i hi
  have hp := hr.at_point h hfit' s (first m)
  have he := hs.source_eq h hfit hm t
  have hu := Row.target_le_upper hz.1 hz.2 hr.one hr.rho
  cases m with
  | front g =>
    have hg : 0 < (g:ℝ) := Rat.cast_pos.mpr hm
    have hn := denom_pos hg ⟨h.pos.le,h.unit.2⟩
    have hq := he rfl
    rw [srcReal] at hq
    rw [Point,hq]
    exact hu.trans (hp.front hc hn)
  | cap =>
    have hq := he rfl
    rw [srcReal] at hq
    rw [Point,hq]
    exact (mul_le_mul_of_nonneg_left hu
      (mul_nonneg (by norm_num) (sub_nonneg.mpr h.unit.2))).trans (hp.cap hc)
  | edge g mix =>
    have hq := he rfl
    rw [srcReal] at hq
    rw [Point,hq]
    exact hu.trans (hp.edge hc)
  | knot x mix =>
    have hq := he rfl
    rw [srcReal] at hq
    rw [Point,hq]
    exact hu.trans (hp.knot hc)
  | plain mix => exact hu.trans (hp.plain hc)

end WeightedHilbert.Tab.D4
