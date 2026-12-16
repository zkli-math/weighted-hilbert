import WeightedHilbert.InsertionCover
import WeightedHilbert.Foundation

/-!
# Geometry and entropy of inserting finitely many copies

A copy in a cell of scale h and level s has masses h²s times the original
masses. Its pole densities are s times the original densities in the
pulled-back coordinate, including at the poles by the convention in Basic.
-/

noncomputable section
open Set MeasureTheory Metric
namespace WeightedHilbert.Insertion

variable {I J T : Type}

namespace Cell

variable (p : Cell) (Y : Family J)

theorem sub_push (z y : ℝ) : z - p.push y = p.scale * (p.pull z - y) := by
  unfold pull push
  have hp := p.scale_pos.ne'
  field_simp
  ring

theorem mem_region {z R : ℝ} : z ∈ p.region R ↔ p.pull z ∈ closedBall 0 R := by
  rw [region, mem_closedBall, mem_closedBall, Real.dist_eq, Real.dist_eq, sub_zero,
    pull, abs_div, abs_of_pos p.scale_pos, div_le_iff₀ p.scale_pos, mul_comm R]

def relocate : Family J where
  x i := p.push (Y.x i)
  b i := p.scale * Y.b i
  m i := p.scale ^ 2 * p.level * Y.m i
  nn i := mul_nonneg (mul_nonneg (sq_nonneg _) p.level_pos.le) (Y.nn i)
  adm := by
    constructor
    · exact fun i => mul_pos p.scale_pos (Y.adm.pos i)
    · intro i j hij
      change p.scale * Y.b i ≤ |p.push (Y.x i) - p.push (Y.x j)|
      rw [show p.push (Y.x i) - p.push (Y.x j) = p.scale * (Y.x i - Y.x j)
        by unfold push; ring, abs_mul, abs_of_pos p.scale_pos]
      exact mul_le_mul_of_nonneg_left (Y.adm.sep i j hij) p.scale_pos.le

theorem mem_relocated {z : ℝ} :
    z ∈ occupied (p.relocate Y).x (p.relocate Y).b ↔ p.pull z ∈ occupied Y.x Y.b := by
  change (∃ i, |z - p.push (Y.x i)| < p.scale * Y.b i) ↔
    ∃ i, |p.pull z - Y.x i| < Y.b i
  simp only [sub_push, abs_mul, abs_of_pos p.scale_pos, mul_lt_mul_iff_right₀ p.scale_pos]

theorem relocated_subset {R : ℝ} (inside : occupied Y.x Y.b ⊆ closedBall 0 R) :
    occupied (p.relocate Y).x (p.relocate Y).b ⊆ p.region R :=
  fun _ hz => p.mem_region.mpr (inside ((p.mem_relocated Y).mp hz))

theorem pole_relocated (i : J) (z : ℝ) :
    pole (p.relocate Y).x (p.relocate Y).m i z =
      p.level * pole Y.x Y.m i (p.pull z) := by
  change p.scale ^ 2 * p.level * Y.m i / (z - p.push (Y.x i)) ^ 2 =
    p.level * (Y.m i / (p.pull z - Y.x i) ^ 2)
  rw [sub_push, mul_pow, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 p.scale_pos.ne'),
    mul_div_assoc]

variable [Fintype J]

theorem weight_relocated :
    weight (p.relocate Y).b (p.relocate Y).m = p.scale * p.level * weight Y.b Y.m := by
  unfold weight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change p.scale ^ 2 * p.level * Y.m j / (p.scale * Y.b j) =
      p.scale * p.level * (Y.m j / Y.b j)
  have hp := p.scale_pos.ne'
  have hb := (Y.adm.pos j).ne'
  field_simp

theorem density_relocated (z : ℝ) :
    density (p.relocate Y).x (p.relocate Y).m z =
      p.level * density Y.x Y.m (p.pull z) := by
  simp only [density, pole_relocated, Finset.mul_sum]

private theorem phi_mul (a t : ℝ) : phi (a * t) = a * phi t + phi a * t := by
  by_cases ha : a = 0
  · simp [phi, ha]
  by_cases ht : t = 0
  · simp [phi, ht]
  unfold phi
  rw [Real.log_mul ha ht]
  ring

theorem entropy_relocated (z : ℝ) :
    entropy (p.relocate Y).x (p.relocate Y).m p.level z =
      p.level * entropy Y.x Y.m 1 (p.pull z) := by
  unfold entropy
  rw [density_relocated, show p.level + p.level * density Y.x Y.m (p.pull z) =
    p.level * (1 + density Y.x Y.m (p.pull z)) by ring]
  simp only [pole_relocated, phi_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold density
  rw [show phi 1 = 0 by simp [phi]]
  ring

end Cell

namespace Family

theorem site_mem (X : Family I) (i : I) : X.x i ∈ occupied X.x X.b :=
  ⟨i, by simpa using X.adm.pos i⟩

private theorem sep_of_disjoint (X : Family I) (Y : Family J)
    (h : Disjoint (occupied X.x X.b) (occupied Y.x Y.b)) (i : I) (j : J) :
    X.b i ≤ |X.x i - Y.x j| := by
  rw [abs_sub_comm]
  exact le_of_not_gt fun hlt => disjoint_left.mp h ⟨i, hlt⟩ (Y.site_mem j)

def fieldSum (f : I → ℝ) (g : T → J → ℝ) : I ⊕ (T × J) → ℝ :=
  Sum.elim f (fun k => g k.1 k.2)

/-- A disjoint family of added configurations, retaining all prescribed radii. -/
def join (X : Family I) (B : T → Family J)
    (ho : ∀ i, Disjoint (occupied X.x X.b) (occupied (B i).x (B i).b))
    (hd : ∀ ⦃i j⦄, i ≠ j → Disjoint (occupied (B i).x (B i).b)
      (occupied (B j).x (B j).b)) : Family (I ⊕ (T × J)) where
  x := fieldSum X.x (fun i => (B i).x)
  b := fieldSum X.b (fun i => (B i).b)
  m := fieldSum X.m (fun i => (B i).m)
  nn := Sum.rec X.nn (fun t => (B t.1).nn t.2)
  adm := by
    constructor
    · exact Sum.rec X.adm.pos (fun t => (B t.1).adm.pos t.2)
    · rintro (i | ⟨i, u⟩) (j | ⟨j, v⟩) h
      · exact X.adm.sep i j (fun e => h (by rw [e]))
      · exact sep_of_disjoint X (B j) (ho j) i v
      · exact sep_of_disjoint (B i) X (ho i).symm u j
      · by_cases hij : i = j
        · subst j
          exact (B i).adm.sep u v (fun e => h (by rw [e]))
        · exact sep_of_disjoint (B i) (B j) (hd hij) u v

variable (X : Family I) (B : T → Family J)
    (ho : ∀ i, Disjoint (occupied X.x X.b) (occupied (B i).x (B i).b))
    (hd : ∀ ⦃i j⦄, i ≠ j → Disjoint (occupied (B i).x (B i).b)
      (occupied (B j).x (B j).b))

theorem mem_join {z : ℝ} :
    z ∈ occupied (X.join B ho hd).x (X.join B ho hd).b ↔
      z ∈ occupied X.x X.b ∨ ∃ i, z ∈ occupied (B i).x (B i).b := by
  constructor
  · rintro ⟨j | ⟨i, j⟩, hj⟩
    · exact Or.inl ⟨j, hj⟩
    · exact Or.inr ⟨i, j, hj⟩
  · rintro (⟨j, hj⟩ | ⟨i, j, hj⟩)
    · exact ⟨Sum.inl j, hj⟩
    · exact ⟨Sum.inr (i, j), hj⟩

variable [Fintype I] [Fintype J] [Fintype T]

theorem weight_join :
    weight (X.join B ho hd).b (X.join B ho hd).m =
      weight X.b X.m + ∑ i, weight (B i).b (B i).m := by
  unfold weight
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem density_join (z : ℝ) :
    density (X.join B ho hd).x (X.join B ho hd).m z =
      density X.x X.m z + ∑ i, density (B i).x (B i).m z := by
  unfold density
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

omit [Fintype T] in
private theorem phi_increment_sum (s : ℝ) (hs : 0 ≤ s) (f : T → ℝ)
    (hf : ∀ i, 0 ≤ f i) (F : Finset T) :
    ∑ i ∈ F, (phi (s + f i) - phi s) ≤ phi (s + ∑ i ∈ F, f i) - phi s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (f i), ← add_assoc]
    have hv := phi_increment_mono hs
      (le_add_of_nonneg_right (Finset.sum_nonneg (fun j (_ : j ∈ F) => hf j))) (hf i)
    linarith

theorem entropy_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (z : ℝ) :
    entropy X.x X.m s z ≤ entropy X.x X.m t z :=
  sub_le_sub (phi_increment_mono hs hst (density_nonneg X.x X.nn z)) le_rfl

theorem entropy_nn {s : ℝ} (hs : 0 ≤ s) (z : ℝ) :
    0 ≤ entropy X.x X.m s z := by
  have h := phi_increment_sum 0 (le_refl _) (fun i => pole X.x X.m i z)
    (fun i => div_nonneg (X.nn i) (sq_nonneg _)) Finset.univ
  have h0 : phi 0 = 0 := by simp [phi]
  simp only [zero_add, h0, sub_zero] at h
  apply le_trans _ (X.entropy_mono (le_refl 0) hs z)
  simpa only [entropy, density, zero_add, h0, sub_zero, sub_nonneg] using h

/-- Each copy can be charged against the same old background. -/
theorem entropy_join (z : ℝ) :
    entropy X.x X.m 0 z + ∑ i, entropy (B i).x (B i).m (density X.x X.m z) z ≤
      entropy (X.join B ho hd).x (X.join B ho hd).m 0 z := by
  have h := phi_increment_sum _ (density_nonneg X.x X.nn z)
    (fun i => density (B i).x (B i).m z)
    (fun i => density_nonneg (B i).x (B i).nn z) Finset.univ
  let g (i : T) := ∑ j, phi (pole (B i).x (B i).m j z)
  have he : (∑ j, phi (pole (X.join B ho hd).x (X.join B ho hd).m j z)) =
      (∑ j, phi (pole X.x X.m j z)) + ∑ i, g i := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  unfold entropy
  rw [density_join, he, zero_add, zero_add, Finset.sum_sub_distrib]
  unfold g
  linarith

end Family

end WeightedHilbert.Insertion
