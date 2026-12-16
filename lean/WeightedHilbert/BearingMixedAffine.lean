import WeightedHilbert.BearingMixedPass
import WeightedHilbert.BearingMixedCutoff

/-!
# Translation, dilation and reflection of the mixed terms

The right half-line has reversed coordinates. Interchanging the two
denominators of the kernel cancels the minus sign from reflection.
-/
noncomputable section
open MeasureTheory Set Filter
namespace WeightedHilbert.Bearing.Mixed
variable {k : ℕ} {A : Row k} {a p q h x : ℝ} {f : ℝ → ℝ}

def push (x h : ℝ) (f : ℝ → ℝ) (z : ℝ) := f ((z-x)/h) / |h|

lemma push_int (x : ℝ) (hh : h ≠ 0) (hf : Integrable f) : Integrable (push x h f) :=
  ((hf.comp_div hh).comp_sub_right _).div_const _

lemma push_integral (x : ℝ) (hh : h ≠ 0) (f : ℝ → ℝ) :
    (∫ z, push x h f z) = ∫ t, f t := by
  unfold push
  rw [integral_div,integral_sub_right_eq_self (fun z => f (z/h)) x,
    Measure.integral_comp_div,smul_eq_mul,mul_div_cancel_left₀ _ (abs_ne_zero.mpr hh)]

lemma scale (x p q z h : ℝ) :
    kernel ((p-x)/h) ((p-x)/h + (q-p)/h) ((z-x)/h) = h*kernel p q z := by
  rw [kernel,kernel,← add_div,show p-x+(q-p) = q-x by ring,
    ← sub_div,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    div_div_eq_mul_div,div_div_eq_mul_div]
  ring

lemma reflect (x p q z h : ℝ) :
    kernel ((x-q)/h) ((x-q)/h+(q-p)/h) ((z-x)/ -h) = h*kernel p q z := by
  have he := scale x q p z (-h)
  rw [div_neg (q-x),div_neg (p-q),← neg_div,← neg_div,neg_sub,neg_sub] at he
  rw [he,kernel,kernel]
  ring

lemma stop_scale (p q z h : ℝ) :
    kernel 0 ((q-p)/h) ((z-p)/h) = h*kernel p q z := by
  simpa only [sub_self,zero_div,zero_add] using scale p p q z h

lemma stop_reflect (p q z h : ℝ) :
    kernel 0 ((q-p)/h) ((z-q)/ -h) = h*kernel p q z := by
  simpa only [sub_self,zero_div,zero_add] using reflect q p q z h

lemma before_cut (p x z : ℝ) (hh : 0 < h) :
    (z-x)/h < (p-x)/h/2 ↔ z < (x+p)/2 := by
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hh]
  constructor <;> intro hw <;> linarith

lemma after_cut (q x z : ℝ) (hh : 0 < h) :
    (z-x)/ -h < (x-q)/h/2 ↔ (x+q)/2 < z := by
  rw [div_neg,← neg_div,neg_sub,lt_div_iff₀ (by norm_num : (0:ℝ) < 2),
    div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hh]
  constructor <;> intro hw <;> linarith

def gap (A : Row k) (i j : Fin k) := (A.x j - A.x i) / A.h

def leftStop (A : Row k) (a : ℝ) (i j : Fin k) :=
  weighted (A.x i) (A.x j) (fun z => Stopping.F (A.expn a i z)) (fun _ => 0)

def rightStop (A : Row k) (a : ℝ) (i j : Fin k) :=
  weighted (A.x i) (A.x j) (fun _ => 0) (fun z => Stopping.F (A.expn a j z))

def through (A : Row k) (a : ℝ) (i j l : Fin k) (z : ℝ) :=
  kernel (A.x i) (A.x j) z * fixed (A.x l) (A.x i) (A.x j) (A.expn a l) z

lemma leftStop_eq (hA : Sound A) (a : ℝ) (i j : Fin k) :
    leftStop A a i j = push (A.x i) A.h (stopCut (gap A i j) (visit a i)) := by
  funext z
  simp only [leftStop,weighted,near,push,stopCut,indicator,mem_Iio,gap,before_cut _ _ _ hA.hp,
    stopTerm,stop_scale,center hA,abs_of_pos hA.hp]
  split
  · rw [mul_assoc,mul_div_cancel_left₀ _ hA.hp.ne']
  · simp

lemma rightStop_eq (hA : Sound A) (a : ℝ) (i j : Fin k) :
    rightStop A a i j =ᵐ[volume] push (A.x j) (-A.h) (stopCut (gap A i j) (visit a j.rev)) := by
  filter_upwards [show ∀ᵐ z : ℝ, z ≠ (A.x i+A.x j)/2 by simp [ae_iff]] with z hz
  simp only [rightStop,weighted,near,push,stopCut,indicator,mem_Iio,gap,after_cut _ _ _ hA.hp,
    stopTerm,stop_reflect,center hA,abs_neg,abs_of_pos hA.hp]
  have he : visit a j.rev ((z-A.x j)/ -A.h) = visit a j ((z-A.x j)/A.h) := by
    rw [div_neg,visit_neg,Fin.rev_rev]
  rw [he,add_comm (A.x j)]
  rcases lt_or_gt_of_ne hz with h|h
  · rw [if_pos h,if_neg h.not_gt,mul_zero,zero_div]
  · rw [if_neg h.not_gt,if_pos h,mul_assoc,mul_div_cancel_left₀ _ hA.hp.ne']


lemma monotone (hA : Sound A) : StrictMono A.x := by
  exact fun i j hij => sub_pos.mp (hA.hp.trans_le (hA.sep i j hij))

lemma through_left (hA : Sound A) (a : ℝ) {i j l : Fin k} (hij : i < j) (hl : l < i) :
    through A a i j l = push (A.x l) A.h (passCut (gap A i j) (gap A l i) (visit a l)) := by
  funext z
  simp only [through,fixed_left (monotone hA hij) (monotone hA hl),pass,closer_left (monotone hA hl),
    push,passCut,indicator,mem_Iio,gap,before_cut _ _ _ hA.hp,passTerm,scale,center hA,abs_of_pos hA.hp]
  split
  · rw [mul_assoc,mul_div_cancel_left₀ _ hA.hp.ne']
  · simp

lemma through_right (hA : Sound A) (a : ℝ) {i j l : Fin k} (hij : i < j) (hl : j < l) :
    through A a i j l = push (A.x l) (-A.h)
      (passCut (gap A i j) (gap A j l) (visit a l.rev)) := by
  funext z
  have he : visit a l.rev ((z-A.x l)/ -A.h) = visit a l ((z-A.x l)/A.h) := by
    rw [div_neg,visit_neg,Fin.rev_rev]
  simp only [through,fixed_right (monotone hA hij) (monotone hA hl),pass,
    closer_right (monotone hA hl),push,passCut,indicator,mem_Iio,gap,after_cut _ _ _ hA.hp,
    passTerm,reflect,center hA,abs_neg,abs_of_pos hA.hp,he]
  split
  · rw [mul_assoc,mul_div_cancel_left₀ _ hA.hp.ne']
  · simp

lemma through_self (hA : Sound A) (a : ℝ) {i j l : Fin k} (hij : i < j) (hl : l = i ∨ l = j) :
    through A a i j l = fun _ => 0 := by
  funext z
  have h := monotone hA hij
  rcases hl with rfl|rfl
  · simp only [through,fixed,near,pass,lt_self_iff_false,if_false,closer_left h]
    split_ifs <;> simp
  · simp only [through,fixed,near,pass,lt_self_iff_false,if_false,closer_right h]
    rw [add_comm (A.x l)]
    split_ifs <;> first | exact mul_zero _ | exfalso;linarith

lemma split_own (A : Row k) (a : ℝ) (i j : Fin k) :
    weighted (A.x i) (A.x j) (A.own a i) (A.own a j) =
      fun z => leftStop A a i j z + rightStop A a i j z + ∑ l, through A a i j l z := by
  funext z
  simp only [leftStop,rightStop,through,weighted,Row.own,Row.passes,fixed,near,pass]
  split <;> simp only [mul_zero,add_zero,zero_add,mul_add,Finset.mul_sum]

end WeightedHilbert.Bearing.Mixed
