import WeightedHilbert.TabIntegralBase
import Arithmetic.TabPolynomialData

/-!
# Soundness of the homogeneous coefficient check

The coefficients obtained by multiplication of the linear factors
are tested on fixed integer data, after clearing one denominator per
row. Nonnegative coefficients imply a nonnegative value for every
pair of nonnegative homogeneous coordinates, including the endpoints.
-/
noncomputable section
namespace WeightedHilbert.Tab.Poly

def value (u : Lin) (a b : ℝ) : ℝ := u.left*a + u.right*b

def factors (a b : ℝ) : List Lin → ℝ
  | [] => 1
  | u :: us => value u a b * factors a b us

def eval (a b : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: cs => (c:ℝ) * a^cs.length + b * eval a b cs

lemma times_length (u : Lin) (c : ℚ) (cs : List ℚ) :
    (times u c cs).length = cs.length + 1 := by
  induction cs generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [times,List.length_cons,ih]

lemma expand_length (c : ℚ) (us : List Lin) :
    (expand c us).length = us.length + 1 := by
  induction us with
  | nil => rfl
  | cons u us ih => rw [expand,times_length,ih,List.length_cons]

lemma eval_times (u : Lin) (c : ℚ) (cs : List ℚ) (a b : ℝ) :
    eval a b (times u c cs) = c*a^cs.length + value u a b * eval a b cs := by
  induction cs generalizing c with
  | nil => simp [eval,times]
  | cons x xs ih =>
    simp only [times,eval,ih,times_length,List.length_cons,value,pow_succ]
    push_cast
    ring

lemma eval_expand (c : ℚ) (us : List Lin) (a b : ℝ) :
    eval a b (expand c us) = c * factors a b us := by
  induction us with
  | nil => simp [eval,expand,factors]
  | cons u us ih =>
    rw [expand,eval_times,ih,factors,Rat.cast_zero]
    ring

def basis (a b : ℝ) (n i : ℕ) : ℝ := a^(n-(i+1)) * b^i

lemma eval_eq (a b : ℝ) (cs : List ℚ) :
    eval a b cs = ∑ i ∈ Finset.range cs.length,
      ((cs[i]?.getD 0 : ℚ):ℝ) * basis a b cs.length i := by
  induction cs with
  | nil => simp [eval]
  | cons c cs ih =>
    rw [eval,ih,List.length_cons,Finset.sum_range_succ',Finset.mul_sum,add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getElem?_cons_succ,basis,basis,Nat.add_sub_add_right,pow_succ]
      ring
    · simp [basis]

def linear (v : PolyVec ℝ) (x : PolyData) : ℝ :=
  v.p0*x.p0 + v.p1*x.p1 + v.b0*x.b0 + v.b1*x.b1 + v.d*x.d +
  v.j0*x.j0 + v.j1*x.j1 + v.k0*x.k0 + v.k1*x.k1

lemma denom_pos (v : PolyVec ℚ) : 0 < denom v := by
  unfold denom
  repeat' first | apply Nat.lcm_pos | exact Rat.den_pos _

lemma cast_scaled (q : ℚ) {n : ℕ} (h : q.den ∣ n) (z : ℤ) :
    (((q.num * ((n / q.den : ℕ) : ℤ)) * z : ℤ) : ℝ) = n * ((q:ℝ)*z) := by
  have hd : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have he : ((n / q.den : ℕ):ℝ)*q.den = (n:ℝ) := by exact_mod_cast Nat.div_mul_cancel h
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Rat.cast_def,← he]
  field_simp

lemma integralRow_eq (v : PolyVec ℚ) (x : PolyData) :
    (((integralRow v).dot x):ℝ) = (denom v:ℝ) * linear (v.map (↑)) x := by
  have h : denom v ∣ denom v := dvd_refl _
  conv_lhs at h => unfold denom
  simp only [Nat.lcm_dvd_iff] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  simp only [integralRow,PolyData.dot,linear,PolyVec.map,Int.cast_add,
    cast_scaled _ h0,cast_scaled _ h1,cast_scaled _ h2,cast_scaled _ h3,
    cast_scaled _ h4,cast_scaled _ h5,cast_scaled _ h6,cast_scaled _ h7,
    cast_scaled _ h8,mul_add]

lemma row_nonneg {p : PolyPiece} {m : PolyMode} {x : PolyData}
    (h : polyCheck (polyForms p m) x = true)
    {i : ℕ} (hi : i < (columns p m).p0.length) :
    0 ≤ linear ((row (columns p m) i).map (↑)) x := by
  have hm : integralRow (row (columns p m) i) ∈ polyForms p m :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have hc := of_decide_eq_true (List.all_eq_true.mp h _ hm)
  have hr : 0 ≤ (((integralRow (row (columns p m) i)).dot x):ℝ) :=
    Int.cast_nonneg.mpr hc
  rw [integralRow_eq] at hr
  exact nonneg_of_mul_nonneg_right hr (Nat.cast_pos.mpr (denom_pos _))

def same_length (v : PolyVec (List ℚ)) : Prop :=
  v.p1.length = v.p0.length ∧ v.b0.length = v.p0.length ∧ v.b1.length = v.p0.length ∧
  v.d.length = v.p0.length ∧ v.j0.length = v.p0.length ∧ v.j1.length = v.p0.length ∧
  v.k0.length = v.p0.length ∧ v.k1.length = v.p0.length

lemma columns_length (p : PolyPiece) (m : PolyMode) : same_length (columns p m) := by
  cases m <;> simp [same_length,columns,send,expand_length,pad,extra]

lemma linear_nonneg {v : PolyVec (List ℚ)} (hlen : same_length v) {x : PolyData}
    (hrow : ∀ i < v.p0.length, 0 ≤ linear ((row v i).map (↑)) x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ linear (v.map (eval a b)) x := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hlen
  simp only [linear,PolyVec.map,eval_eq,h1,h2,h3,h4,h5,h6,h7,h8,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i hi => ?_
  have hp : 0 ≤ basis a b v.p0.length i := by unfold basis; positivity
  have h := mul_nonneg (hrow i (Finset.mem_range.mp hi)) hp
  refine h.trans_eq ?_
  unfold linear row PolyVec.map
  ring

/-- A successful check bounds the homogeneous polynomial on the whole
nonnegative quadrant. -/
theorem checked {p : PolyPiece} {m : PolyMode} {x : PolyData}
    (h : polyCheck (polyForms p m) x = true) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ linear ((columns p m).map (eval a b)) x :=
  linear_nonneg (columns_length p m) (fun _ hi => row_nonneg h hi) ha hb

end WeightedHilbert.Tab.Poly
