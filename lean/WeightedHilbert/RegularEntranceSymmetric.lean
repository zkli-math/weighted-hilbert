import WeightedHilbert.RegularEntranceUnroll

/-!
# Reflection about the center of the string

An alternative to subdivision of the entrance interval, following
the secondary calculation. The single variable t is y/(1+cy) where
c is the central index. Averaging a reflected pair leaves three
nonnegative factors for the even powers of the displacement.
-/
noncomputable section
namespace WeightedHilbert.RegularEntrance

private def term (d w B C T t : ℝ) : ℝ :=
  (1-d^2*t^2) * (B/(1+w*t)^2 + C*t/(1+w*t)^3 + T*t^3/(1+w*t)^5)

private lemma centered (c w B C T y : ℝ) (h : 0 < 1+c*y) :
    G (2*c+1) (c+w) B C T y = term (c+1) w B C T (y/(1+c*y)) := by
  have hd : 1+(c+w)*y = (1+c*y) * (1+w*(y/(1+c*y))) := by
    rw [mul_add, mul_one, mul_left_comm (1+c*y) w _, mul_div_cancel₀ _ h.ne']
    ring
  have hn : (1-y)*(1+(2*c+1)*y) = (1+c*y)^2 * (1-(c+1)^2*(y/(1+c*y))^2) := by
    rw [mul_sub, mul_one, mul_left_comm ((1+c*y)^2) ((c+1)^2) _, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero 2 h.ne')]
    ring
  rw [G, hd, hn, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 h.ne'),
    div_mul_eq_div_div, term]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private def r₀ (q : ℝ) : ℝ := (3-q)/(1-q)^2
private def r₁ (q : ℝ) : ℝ := (3+q)/(1-q)^3
private def r₂ (q : ℝ) : ℝ := (1+10*q+5*q^2)/(1-q)^5

set_option maxHeartbeats 700000 in
private lemma average (B C T z : ℝ) (hz : z^2 < 1) :
    ((B/(1+z)^2 + C/(1+z)^3 + T/(1+z)^5) +
      (B/(1-z)^2 - C/(1-z)^3 + T/(1-z)^5)) / 2 =
      B + r₀ (z^2)*z^2*B - r₁ (z^2)*z*C + r₂ (z^2)*T := by
  have hp : 0 < 1+z := by nlinarith [sq_nonneg (z+1)]
  have hm : 0 < 1-z := by nlinarith [sq_nonneg (z-1)]
  have he : 1-z^2 = (1+z)*(1-z) := by ring
  rw [r₀, r₁, r₂, he]
  field_simp
  ring

private lemma scaled_bounds {q f : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/70)
    (hf : 0 ≤ f) (hf' : f ≤ 1-q) :
    f * r₀ q ≤ 303/100 ∧ 0 ≤ f * r₁ q ∧ f * r₁ q ≤ 311/100 ∧ f * r₂ q ≤ 122/100 := by
  have hd : 0 < 1-q := by linarith
  have h₀ : 0 ≤ r₀ q := div_nonneg (by linarith) (sq_nonneg _)
  have h₁ : 0 ≤ r₁ q := by unfold r₁; positivity
  have h₂ : 0 ≤ r₂ q := by unfold r₂; positivity
  refine ⟨(mul_le_mul_of_nonneg_right hf' h₀).trans ?_, mul_nonneg hf h₁,
    (mul_le_mul_of_nonneg_right hf' h₁).trans ?_, (mul_le_mul_of_nonneg_right hf' h₂).trans ?_⟩
  · rw [r₀, sq, div_mul_eq_div_div, mul_div_cancel₀ _ hd.ne', div_le_iff₀ hd]
    linarith
  · rw [r₁, pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ hd.ne']
    apply (div_le_iff₀ (pow_pos hd 2)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-1/70)
      (by linarith : (1:ℝ)-1/70 ≤ 1-q) 2
    linarith
  · rw [r₂, pow_succ (1-q) 4, div_mul_eq_div_div, mul_div_cancel₀ _ hd.ne']
    apply (div_le_iff₀ (pow_pos hd 4)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-1/70)
      (by linarith : (1:ℝ)-1/70 ≤ 1-q) 4
    linarith [pow_le_pow_left₀ hq hq' 2]

def loss (d w B C : ℝ) : ℝ := (d^2 - 303/100*w^2)*B - 311/100*|w*C|

private lemma estimate {d w B C A t : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (ht : 0 ≤ t) (ht' : t ≤ 1/216) (hw : (w*t)^2 ≤ 1/70)
    (hf : 0 ≤ 1-d^2*t^2) (hf' : 1-d^2*t^2 ≤ 1-(w*t)^2) :
    (term d w B C (20/3*A) t + term d (-w) B (-C) (20/3*A) t)/2 ≤
      B - t^2*(loss d w B C - 38/1000*A) := by
  let f := 1-d^2*t^2
  let q := (w*t)^2
  obtain ⟨ha,hb,hc,he⟩ := scaled_bounds (sq_nonneg _) hw hf hf'
  have h₀ := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ w^2*t^2*B by positivity)
  have h₁ : f * r₁ q * (-(w*C)) ≤ 311/100 * |w*C| :=
    (mul_le_mul_of_nonneg_left (neg_le_abs _) hb).trans
      (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  have h₂ : f * r₂ q * t * (20/3) ≤ 38/1000 := by
    refine (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right he ht).trans
        (mul_le_mul_of_nonneg_left ht' (by norm_num))) (by norm_num : 0 ≤ (20:ℝ)/3)).trans ?_
    norm_num
  have hid :
      (term d w B C (20/3*A) t + term d (-w) B (-C) (20/3*A) t)/2 =
      f * (B + r₀ q*q*B - r₁ q*(w*t)*(C*t) + r₂ q*(20/3*A*t^3)) := by
    unfold q f
    rw [← average B (C*t) _ _ (by linarith : (w*t)^2 < 1), term, term]
    simp only [neg_mul, ← sub_eq_add_neg, neg_div]
    ring
  rw [hid, loss]
  have h₁' := mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)
  have h₂' := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ A*t^2 by positivity)
  dsimp [q, f] at *
  linarith only [h₀, h₁', h₂']

open Regular Stopping Set MeasureTheory

variable {n : ℕ} {m : Fin n → ℝ} {y D : ℝ}

def center (n : ℕ) : ℝ := ((n:ℝ)-1)/2

def displacement (i : Fin n) : ℝ := i.val - center n

def siteLoss (m : Fin n → ℝ) (i : Fin n) : ℝ :=
  loss (center n + 1) (displacement i) (moment m i) (linear m i)

def score (m : Fin n → ℝ) : ℝ :=
  (∑ i, siteLoss m i) - 38/1000 * (∑ i, m i)^2

private lemma center_bounds (hn : 33 ≤ n) (hn' : n ≤ 55) :
    16 ≤ center n ∧ center n ≤ 27 := by
  have hl : (33:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (n:ℝ) ≤ 55 := by exact_mod_cast hn'
  unfold center
  constructor <;> linarith

private lemma offset (i : Fin n) : |displacement i| ≤ center n := by
  have hu : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  rw [abs_le]
  unfold displacement center
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) i.val)]

private lemma parameter_bounds {c w : ℝ} (hc : 16 ≤ c) (hc' : c ≤ 27)
    (hw : |w| ≤ c) (hy : y ∈ Icc (0 : ℝ) (1/200)) :
    let t := y/(1+c*y)
    0 ≤ t ∧ t ≤ 1/216 ∧ (w*t)^2 ≤ 1/70 ∧
      0 ≤ 1-(c+1)^2*t^2 ∧ 1-(c+1)^2*t^2 ≤ 1-(w*t)^2 := by
  let t := y/(1+c*y)
  have hy' := hy.1
  have hc₀ : 0 < c := by linarith
  have hd : 0 < 1+c*y := by positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1/(200+c) := by
    rw [show t = y/(1+c*y) from rfl, div_le_div_iff₀ hd (by positivity)]
    linarith [hy.2]
  have ht₀ : t ≤ 1/216 :=
    ht'.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hq : |w*t| ≤ 27/227 := by
    rw [abs_mul, abs_of_nonneg ht]
    refine (mul_le_mul hw ht' ht hc₀.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 200+c)]
    linarith
  refine ⟨ht,ht₀,?_,?_,?_⟩
  · rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hq 2).trans (by norm_num)
  · have hl := mul_le_mul (show c+1 ≤ 28 by linarith) ht₀ ht (by norm_num)
    rw [← mul_pow]
    have h := pow_le_pow_left₀ (show 0 ≤ (c+1)*t by positivity) hl 2
    linarith
  · have hh := pow_le_pow_left₀ (abs_nonneg _) (show |w| ≤ c+1 by linarith) 2
    rw [sq_abs] at hh
    rw [mul_pow]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) _

private lemma reflected_bound (hn : 33 ≤ n) (hn' : n ≤ 55)
    (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (i : Fin n) (hy : y ∈ Icc (0 : ℝ) (1/200)) :
    (terms m i y + terms m i.rev y)/2 ≤ moment m i -
      (y/(1+center n*y))^2 * (siteLoss m i - 38/1000*(m i * ∑ j, m j)) := by
  let c := center n
  let w := displacement i
  have hc : 2*c+1 = (n:ℝ) := by dsimp [c,center]; ring
  have hw : c+w = (i.val:ℝ) := by dsimp [w,displacement,c]; ring
  have hr : c+ -w = (i.rev.val:ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub (show i.val+1 ≤ n from i.isLt), Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨hl,hu⟩ := center_bounds hn hn'
  have hy' := hy.1
  have hc' : 0 < c := by dsimp [c]; linarith
  have hd : 0 < 1+c*y := by positivity
  have e₁ := centered c w (moment m i) (linear m i) (cubic m i) y hd
  have e₂ := centered c (-w) (moment m i.rev) (linear m i.rev) (cubic m i.rev) y hd
  rw [hc, hw] at e₁
  rw [hc, hr] at e₂
  have hB : 0 ≤ moment m i := setIntegral_nonneg measurableSet_Ioi fun _ hv =>
    add_nonneg (K_pos hm i hv).le (K_pos hm i.rev hv).le
  have hA := mul_nonneg (hm i).le (mass_sum_pos hm i).le
  obtain ⟨ht,ht',hq,hf,hf'⟩ := parameter_bounds hl hu (offset i) hy
  have ht₀ : cubic m i = 20/3*(m i * ∑ j, m j) := by rw [cubic, mul_assoc]
  have ht₁ : cubic m i.rev = cubic m i := by rw [cubic, cubic, href]
  rw [terms, terms, e₁, e₂, moment_rev, linear_rev, ht₁, ht₀]
  exact estimate hB hA ht ht' hq hf hf'

/-- A single scalar score suffices for every small y. -/
theorem sum_terms_of_score (hn : 33 ≤ n) (hn' : n ≤ 55)
    (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i) (hs : 0 ≤ score m)
    (hy : y ∈ Icc (0 : ℝ) (1/200)) :
    ∑ i, terms m i y ≤ ∑ i, moment m i := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => reflected_bound hn hn' hm href i hy
  have he : ∑ i : Fin n, terms m i.rev y = ∑ i, terms m i y :=
    Equiv.sum_comp Fin.revPerm (fun i => terms m i y)
  rw [← Finset.sum_div, Finset.sum_add_distrib, he, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  have h' := mul_nonneg (sq_nonneg (y/(1+center n*y))) hs
  unfold score at h'
  linarith only [h,h']

theorem entry_of_score (hn : 33 ≤ n) (hn' : n ≤ 55)
    (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hi : ∀ i, IntegrableOn (K m i) (Ioi 0))
    (hB : ∑ i, moment m i ≤ ((n:ℝ)+1)*D) (hs : 0 ≤ score m)
    (i : Fin n) (h₀ : i.val = 0) (hy : y ∈ Ioc (0 : ℝ) (1/200)) :
    (1-y) * B (ray m D i) (ray m D i.rev) y 1 ≤ D := by
  refine small_entry_of_terms hm href hi i h₀ ⟨hy.1, by linarith [hy.2]⟩ ?_
  exact (sum_terms_of_score hn hn' hm href hs ⟨hy.1.le, hy.2⟩).trans hB

end WeightedHilbert.RegularEntrance
