import Mathlib.Analysis.Real.Pi.Bounds
import WeightedHilbert.Compression
import WeightedHilbert.Phase
import WeightedHilbert.StoppingBound

/-!
# One stopping rule at every site

Section 5 is a special case of Lemma 6.1. Take a constant positive
continuation allowance, zero correction, and the same exponent in
both directions. No discretization of the real spacings is needed.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.OneProfile
open Stopping

def profile (f : ℝ → ℝ) (d : ℝ) : Ray where
  K := f
  R := 0
  P := fun _ => d
  T := (∫ v in Ioi (0:ℝ), F (f v) / v^2) + d
  ξ := 0

variable {f : ℝ → ℝ} {d c p q : ℝ}

structure Bounds (f : ℝ → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  integrable : IntegrableOn f (Ioi 0)
  positive : ∀ v, 0 < v → 0 < f v
  stop : IntegrableOn (fun v => F (f v) / v^2) (Ioi 0)
  pass : ∀ y ∈ Ioc (0:ℝ) 1,
    (1+y) * ((∫ v in Ioi (0:ℝ), f v / (1+y*v)^2) +
      (∫ v in Ioo (0:ℝ) (1/(2*y)), f v / (1-y*v)^2)) ≤ d

@[simp] lemma k_profile (f : ℝ → ℝ) (d p : ℝ) :
    k (profile f d) p = f := by funext v; simp [k, profile]

@[simp] lemma A_profile (f : ℝ → ℝ) (d p : ℝ) :
    A (profile f d) p = ∫ v in Ioi (0:ℝ), F (f v) / v^2 := by simp [A]

lemma Bounds.good (h : Bounds f d) (hp : p ∈ Ioc (0:ℝ) 1) : Good (profile f d) p := by
  refine ⟨hp, fun _ _ => le_rfl, ?_, fun _ _ => h.pos, h.integrable, ?_, ?_, le_rfl, ?_⟩
  · simpa using h.positive
  · exact aestronglyMeasurable_zero
  · simpa using h.stop
  · simp [profile]

lemma Bounds.continuation (h : Bounds f d) {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) (q : ℝ) :
    B (profile f d) (profile f d) y q ≤ d := by
  have hh : (1+y) * J (profile f d) (profile f d) y q ≤ d := by
    rw [J, k_profile]
    exact h.pass y hy
  have hden : 0 < 1+y := by linarith [hy.1]
  rw [B]
  change y * J _ _ _ _ + 1/(1+y)*d ≤ d
  apply (mul_le_mul_iff_right₀ hden).mp
  rw [mul_add, ← mul_assoc (1+y) (1/(1+y)), mul_div_cancel₀ _ hden.ne', one_mul]
  linarith [mul_le_mul_of_nonneg_left hh hy.1.le]

lemma Bounds.gap (h : Bounds f d) (hp : p ∈ Ioc (0:ℝ) 1) (hq : q ∈ Ioc (0:ℝ) 1) :
    First (profile f d) (profile f d) (profile f d) p q ∧
    Tail (profile f d) (profile f d) (profile f d) p q := by
  constructor
  · rw [First, A_profile]
    exact add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (h.continuation hq q) hp.1.le).trans
        (mul_le_of_le_one_left h.pos.le hp.2))
  · apply slide_tail (h.good hp)
    · intro v z _ hvz _
      change (1-z)*d - (1-v)*d ≤ 0*(z-v)
      nlinarith [h.pos]
    · intro u hu _
      refine ⟨u, ⟨w_le hp hu, le_rfl⟩, ?_⟩
      have hy : q*u ∈ Ioc (0:ℝ) 1 :=
        ⟨mul_pos hq.1 hu.1, (mul_le_of_le_one_left hu.1.le hq.2).trans hu.2.le⟩
      exact mul_le_mul_of_nonneg_left (h.continuation hy q) (sub_nonneg.mpr hu.2.le)

variable {n : ℕ} {x b : Fin n → ℝ}

/-- The endpoint convention sets the last ratio equal to one. -/
def rightRatio (x b : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val+1 < n then b i / (x ⟨i.val+1,h⟩ - x i) else 1

def leftRatio (x b : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then b i / (x i - x ⟨i.val-1,by omega⟩) else 1

lemma right_ratio (hx : StrictMono x) (hb : Admissible x b) (i : Fin n) :
    rightRatio x b i ∈ Ioc (0:ℝ) 1 := by
  unfold rightRatio
  split
  · rename_i h
    let j : Fin n := ⟨i.val+1,h⟩
    have hij : i < j := Nat.lt_succ_self _
    have hd := sub_pos.mpr (hx hij)
    refine ⟨div_pos (hb.pos i) hd, (div_le_one hd).mpr ?_⟩
    simpa only [abs_sub_comm (x i), abs_of_pos hd] using hb.sep i j hij.ne
  · exact ⟨zero_lt_one,le_rfl⟩

lemma left_ratio (hx : StrictMono x) (hb : Admissible x b) (i : Fin n) :
    leftRatio x b i ∈ Ioc (0:ℝ) 1 := by
  unfold leftRatio
  split
  · rename_i h
    let j : Fin n := ⟨i.val-1,by omega⟩
    have hji : j < i := show i.val-1 < i.val by omega
    have hd := sub_pos.mpr (hx hji)
    refine ⟨div_pos (hb.pos i) hd, (div_le_one hd).mpr ?_⟩
    simpa only [abs_of_pos hd] using hb.sep i j hji.ne'
  · exact ⟨zero_lt_one,le_rfl⟩

lemma Bounds.tests (h : Bounds f d) (hx : StrictMono x) (hb : Admissible x b)
    (hc : (∫ v in Ioi (0:ℝ), F (f v) / v^2) + d ≤ Real.pi * c) :
    Tests x b c (fun _ => profile f d) (fun _ => profile f d)
      (rightRatio x b) (leftRatio x b) := by
  have hr := right_ratio hx hb
  have hl := left_ratio hx hb
  refine ⟨fun i => h.good (hr i), fun i => h.good (hl i), ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [profile]
    linarith
  · intro i hi
    refine ⟨by simp [rightRatio, hi], ?_⟩
    rw [A_profile]
    exact le_add_of_nonneg_right h.pos.le
  · intro i hi
    refine ⟨by simp [leftRatio, hi], ?_⟩
    rw [A_profile]
    exact le_add_of_nonneg_right h.pos.le
  · intro i j hij
    obtain ⟨a,b'⟩ := h.gap (hr i) (hl j)
    obtain ⟨c',d'⟩ := h.gap (hl j) (hr i)
    refine ⟨?_, ?_, a,b',c',d'⟩
    · rw [rightRatio, dif_pos (show i.val+1 < n by omega),
        show (⟨i.val+1,by omega⟩ : Fin n) = j from Fin.ext hij]
    · rw [leftRatio, dif_pos (show 0 < j.val by omega),
        show (⟨j.val-1,by omega⟩ : Fin n) = i from Fin.ext (by simp [← hij])]

theorem Bounds.works (h : Bounds f d)
    (hc : (∫ v in Ioi (0:ℝ), F (f v) / v^2) + d ≤ Real.pi * c) : Works c := by
  apply works_of_compressed phaseIdentity phaseMaximum
  apply compressedBound phaseIdentity phaseMaximum
  intro n x b hx hb _
  exact ⟨_,_,_,_,h.tests hx hb.toAdmissible hc⟩

/-- The single-profile lemma in the normalization of Section 5. -/
theorem one_profile (h : Bounds f d) :
    Works (((∫ v in Ioi (0:ℝ), F (f v) / v^2) + d) / Real.pi) :=
  h.works (by rw [mul_div_cancel₀ _ Real.pi_pos.ne'])

/-- The explicit numbers of the warm-up, with its profile estimates
isolated from their consequence for arbitrary separated sets. -/
theorem works319 (hw : ∃ f : ℝ → ℝ, IntegrableOn f (Ioi 0) ∧
    (∀ v, 0 < v → 0 < f v) ∧ IntegrableOn (fun v => F (f v) / v^2) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ), F (f v) / v^2) < 4.311 ∧
    ∀ y ∈ Ioc (0:ℝ) 1, (1+y) * ((∫ v in Ioi (0:ℝ), f v / (1+y*v)^2) +
      (∫ v in Ioo (0:ℝ) (1/(2*y)), f v / (1-y*v)^2)) ≤ 5.707) :
    Works 3.19 := by
  obtain ⟨g,hg,hpos,hs,hA,hJ⟩ := hw
  have h : Bounds g 5.707 := ⟨by norm_num,hg,hpos,hs,hJ⟩
  apply Bounds.works h
  linarith [Real.pi_gt_d4]

end WeightedHilbert.OneProfile
