import WeightedHilbert.BearingInterFourth
import WeightedHilbert.BearingInterEntropy

/-!
# The term involving distortion of the receiving block

The contribution from each other block is detected already by its
first site. Taking this subset in the full density keeps the original
nearest distances unchanged.
-/
noncomputable section
open MeasureTheory Finset
namespace WeightedHilbert.Bearing.Inter
open Profile Gap
open scoped Classical

variable {n : ℕ} {b x y : Fin n → ℝ} {A B : Block b} {u : Fin n → ℂ} {s : Finset (Block b)}
  {a μ : ℝ} {z : ℝ}

def second (x : Fin n → ℝ) (A B : Block b) :=
  radius B * radius A / dist (row x A) (row x B) ^ 2

def influx (x : Fin n → ℝ) (u : Fin n → ℂ) (s : Finset (Block b)) (A : Block b) :=
  ∑ B ∈ s.erase A, weightB u B * second x A B

lemma influx_nn (hb : ∀ i, 0 < b i) (hs : Selected x b u s) (A : Block b) :
    0 ≤ influx x u s A := by
  refine sum_nonneg fun B hB => mul_nonneg (hs.positive _ (mem_erase.mp hB).2).le ?_
  exact div_nonneg (mul_nonneg (radius_pos hb B).le (radius_pos hb A).le) (sq_nonneg _)

lemma local_distance (hx : StrictMono x) (hb : Admissible x b) (hy : StrictMono y)
    (hyb : Admissible y b) (hc : ClosedGaps n y b) (hl : Layout x b s)
    (hA : A ∈ s) (hB : B ∈ s) (hne : A ≠ B) (hz : Rate.Localized y b A.first z) :
    0 < |z-y B.first| ∧ |z-y B.first| ≤ 100 * dist (row x A) (row x B) := by
  have hap := hl.disjoint _ hA _ hB hne
  have hp := (dist_ge hb.pos hap).1
  have hfirst := first_dist hx hb hy hc (hl.regular _ hA) (hl.regular _ hB) hap
  have hi : A.first ≠ B.first := (first_injective hb.pos).ne hne
  have ht := hyb.sep _ _ hi
  have ha := hb.pos A.first
  have h₁ : |z-y A.first| ≤ b A.first := by
    rw [abs_of_nonneg (by linarith only [hz.1,ha] : 0 ≤ z-y A.first)]
    linarith only [hz.2,ha]
  refine ⟨lt_of_lt_of_le (by have := hb.pos B.first; positivity : (0:ℝ) < 3/10 * b B.first)
    (Rate.far_all hyb hz _),?_⟩
  linarith only [hp,hfirst,ht,h₁,abs_sub_le z (y A.first) (y B.first)]

lemma income_site (hx : StrictMono x) (hb : Admissible x b) (hy : StrictMono y)
    (hyb : Admissible y b) (hc : ClosedGaps n y b) (hs : Selected x b u s)
    (hA : A ∈ s) (hB : B ∈ s) (hne : A ≠ B) (hz : Rate.Localized y b A.first z) :
    weightB u B * second x A B ≤ 10^7 * (b A.first * pole y (mass u) B.first z) := by
  have lay := layout hx hb hs
  have hp := (dist_ge hb.pos (lay.disjoint A hA B hB hne)).1
  obtain ⟨hd,hdist⟩ := local_distance hx hb hy hyb hc lay hA hB hne hz
  rw [second,← mul_div_assoc,← mul_assoc,pole,← sq_abs (z-y B.first),← mul_div_assoc (b A.first),
    mul_comm (b A.first) (mass u B.first),show (10:ℝ)^7 = 1000*100^2 by norm_num]
  have hm := mass_nonneg u B.first
  have ha := hb.pos A.first
  refine kernel_comparison 2 (by positivity) ?_ hd hp hdist
  rw [← mul_assoc (1000:ℝ)]
  exact mul_le_mul (weight_mass hb.pos hs hB) (radius_first A)
    (radius_pos hb.pos A).le (by positivity)

lemma income_density (hx : StrictMono x) (hb : Admissible x b) (hy : StrictMono y)
    (hyb : Admissible y b) (hc : ClosedGaps n y b) (hs : Selected x b u s)
    (hA : A ∈ s) (hz : Rate.Localized y b A.first z) :
    influx x u s A / 10^7 ≤ b A.first * density y (mass u) z := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 10^7),mul_comm _ ((10:ℝ)^7)]
  unfold influx
  refine (sum_le_sum fun B hB => income_site hx hb hy hyb hc hs hA (mem_erase.mp hB).2
    (mem_erase.mp hB).1.symm hz).trans ?_
  rw [← mul_sum,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (hb.pos _).le
  exact first_sum hb.pos _ (g := fun i => pole y (mass u) i z)
    (fun i => div_nonneg (mass_nonneg _ _) (sq_nonneg _))

def receiveCost := 10^13 / Real.exp (-100000)

lemma receiveCost_pos : 0 < receiveCost := by unfold receiveCost; positivity

variable (p : Plan y b u a)

theorem income_bound (h : Crossing a μ) (hx : StrictMono x) (hb : Admissible x b)
    (hy : StrictMono y) (hyb : Admissible y b) (hc : ClosedGaps n y b) (he : p.y = y)
    (hs : Selected x b u s) (hA : A ∈ s) :
    influx x u s A ≤ receiveCost * (Rate.raw p A.first + weightB u A) := by
  have hi := reverse_point p A.first h he
    (div_nonneg (influx_nn hb.pos hs A) (by norm_num : (0:ℝ) ≤ 10^7))
    (fun _ => income_density hx hb hy hyb hc hs hA)
  rw [receiveCost,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _)]
  linarith only [hi,first_weight_le hb.pos u A]

theorem incoming_sum (h : Crossing a μ) (hx : StrictMono x) (hb : Admissible x b)
    (hy : StrictMono y) (hyb : Admissible y b) (hc : ClosedGaps n y b) (he : p.y = y)
    (hs : Selected x b u s) :
    (∑ B ∈ s, ∑ A ∈ s.erase B, weightB u B * (errB x A * second x A B)) ≤
      receiveCost * ((∫ z, p.err z) + ∑ A ∈ s, weightB u A * errB x A) := by
  rw [swap s (fun A B => weightB u B * (errB x A * second x A B))]
  have hsum := (first_sum hb.pos s (Rate.raw_nn p)).trans (Rate.raw_sum p hy hyb)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right hsum _) receiveCost_pos.le)
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun A hA => ?_
  have hnn := err_nn hx hb A
  simp_rw [mul_left_comm (weightB u _) (errB x A)]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (income_bound p h hx hb hy hyb hc he hs hA) hnn).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ receiveCost_pos.le
  have h₁ : errB x A ≤ 1 := (hs.distortion _ hA).trans (by norm_num)
  linarith only [mul_le_of_le_one_left (Rate.raw_nn p A.first) h₁]

end WeightedHilbert.Bearing.Inter
