import WeightedHilbert.PairMaximum
import WeightedHilbert.Rounds
import WeightedHilbert.Nonvanishing

/-!
# The two fixed patterns

At an active length normalize a maximizing vector so that its sum
is a(n+1). Its masses give an insertion pattern whose gain is positive
at every level below μ. The two signs of the slope let the two
patterns cover opposite sides of the crossing.
-/

noncomputable section
namespace WeightedHilbert.Insertion
open scoped Matrix

variable {n : ℕ} {a μ t c : ℝ}

def pattern (u : Fin n → ℂ) : Family (Fin n) :=
  ⟨grid n,fun _ => 1,mass u,grid_admissible n,mass_nonneg u⟩

def Normalized (u : Fin n → ℂ) (a μ : ℝ) : Prop :=
  (∑ i, u i) = ((a * ((n:ℝ)+1) : ℝ) : ℂ) ∧
    0 < Pair.W u ∧ model n a u = μ * Pair.W u

theorem normalized_exists (hn : 0 < n) (ha : 0 < a)
    (he : curve n a = μ) :
    ∃ u : Fin n → ℂ, Normalized u a μ := by
  obtain ⟨v,hv,ev,_⟩ := curve_attained hn a
  change (∑ i, mass v i) = 1 at hv
  have eq := ev.symm.trans he
  have hne := Algebraic.maximizing_sum_ne hn hv ev.symm
  let z : ℂ := ((a * ((n:ℝ)+1) : ℝ) : ℂ) / (∑ i, v i)
  have hne' : z ≠ 0 := div_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_pos ha (by positivity)).ne') hne
  have hw : Pair.W (fun i => z*v i) = Complex.normSq z := by
    simp only [Pair.W,mass_mul,← Finset.mul_sum,hv,mul_one]
  refine ⟨fun i => z * v i, ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum,div_mul_cancel₀ _ hne]
  · rw [hw]
    exact Complex.normSq_pos.mpr hne'
  · rw [model_mul,eq,hw,mul_comm]

theorem Normalized.B {u : Fin n → ℂ} (h : Normalized u a μ) :
    Pair.B u = a^2*((n:ℝ)+1) := by
  rw [Pair.B,h.1,Complex.normSq_ofReal]
  field_simp

theorem Normalized.sign {u : Fin n → ℂ} (hu : Normalized u a μ)
    (h : Crossing a μ) (ht : 0 < t) (hp : Pencil.Strict n t (31581133/10^7)) :
    0 < (a-t) * (diag n u - ((n:ℝ)+1)) := by
  have hn : u ≠ 0 := by
    intro hz
    simpa [hz,Pair.W] using hu.2.1
  have hl := hp u hn
  have hlt : (31581133:ℝ)/10^7 < μ :=
    (show (31581133:ℝ)/10^7 < Pencil.L by norm_num [Pencil.L]).trans h.digits.1
  have hh := Pair.defect_sign u h.pos ht
    (hl.trans ((mul_lt_mul_of_pos_right hlt hu.2.1).trans_eq hu.2.2.symm))
  rw [Pair.defect,hu.B] at hh
  apply pos_of_mul_pos_left _ (sq_nonneg a)
  linarith only [hh]

theorem Normalized.profitable {u : Fin n → ℂ} (hu : Normalized u a μ)
    (hn : 0 < n) (ha : 0 < a) (hc : c < μ)
    (ht : 0 ≤ (t-a) * (diag n u - ((n:ℝ)+1))) :
    0 < gain (pattern u) c t := by
  have hi := phase_le_energy phaseIdentity phaseMaximum
    (grid_admissible n).injective u (r := 1) zero_le_one
  rw [phase,hu.1,Complex.ofReal_re,one_pow] at hi
  have he := hu.2.2
  rw [Pair.expand,hu.B,show a^2 * ((n:ℝ)+1) / a = a*((n:ℝ)+1) by field_simp] at he
  have hw : weight (fun _ => 1) (mass u) = Pair.W u := by simp [weight,Pair.W]
  simp only [gain,pattern,hw,exterior_grid hn,spanLength_grid hn]
  linarith only [hi,he,ht,mul_lt_mul_of_pos_right hc hu.2.1]



/-- With this normalization the equation is the same one used in the
upper bound to choose the stopping probabilities. -/
theorem Normalized.equation {u : Fin n → ℂ} (hu : Normalized u a μ)
    (ha : 0 < a) (hb : ModelBound n a μ) :
    Algebraic.core n a μ *ᵥ u = 1 := by
  have hr : Algebraic.residual n a μ *ᵥ u = 0 := by
    rw [← (Algebraic.residual_psd hb).dotProduct_mulVec_zero_iff,
      Algebraic.residual_value,hu.2.2]
    simp [Pair.W]
  have hd : (a : ℂ) * ((n:ℂ)+1) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (mul_pos ha (show 0 < (n:ℝ)+1 by positivity)).ne'
  rw [Algebraic.residual, Matrix.sub_mulVec, sub_eq_zero] at hr
  rw [show Algebraic.core n a μ *ᵥ u = _ from hr]
  funext i
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,← Finset.mul_sum,hu.1,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,
    Pi.one_apply,div_mul_cancel₀ _ hd]

theorem Normalized.unique {u v : Fin n → ℂ} (hu : Normalized u a μ)
    (hv : Normalized v a μ) (ha : 0 < a) (hb : ModelBound n a μ) : u = v := by
  by_contra hne
  have he : Algebraic.core n a μ *ᵥ (u-v) = 0 := by
    rw [Matrix.mulVec_sub,hu.equation ha hb,hv.equation ha hb,sub_self]
  apply Algebraic.core_sum_ne (sub_ne_zero.mpr hne) he
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,hu.1,hv.1,sub_self]

theorem normalized_unique (hn : 0 < n) (ha : 0 < a) :
    ∃! u : Fin n → ℂ, Normalized u a (curve n a) := by
  obtain ⟨u,h⟩ := normalized_exists hn ha rfl
  exact ⟨u,h,fun _ h' => h'.unique h ha (modelBound_curve hn a)⟩

/-- The two patterns are fixed before the target c is chosen. Only their
placement, the numbers of rounds and the final phases can depend on c. -/
theorem two_stages :
    ∃ (a : ℝ) (u : Fin 42 → ℂ) (v : Fin 43 → ℂ),
      Crossing a answer ∧ Normalized u a answer ∧ Normalized v a answer ∧
      ∀ c : ℝ, 0 ≤ c → c < answer →
      ∃ M Z : State, Reach (pattern u) start M ∧ Reach (pattern v) M Z ∧
        ∃ (w : Z.I → ℂ) (b : Z.I → ℝ), mass w = Z.family.m ∧ Nearest Z.family.x b ∧
          c * W b w < ‖hilbertSum Z.family.x w‖ := by
  obtain ⟨a,h⟩ := crossing_exists
  obtain ⟨u,hu⟩ := normalized_exists (by decide) h.pos h.left
  obtain ⟨v,hv⟩ := normalized_exists (by decide) h.pos h.right
  have h₀ := hu.sign h (by norm_num) Pencil.anchor42
  have h₁ := hv.sign h (by norm_num) Pencil.anchor43
  have hl := abs_lt.mp h.location
  unfold Pencil.c at hl
  have h₂ := h.digits.1
  unfold Pencil.L at h₂
  have hma : a < answer := by linarith only [hl.2,h₂]
  have hp := pos_of_mul_pos_right h₀ (by linarith only [hl.1] : 0 ≤ a - 964/1000)
  have hn := neg_of_mul_pos_right h₁ (by linarith only [hl.2] : a-965/1000 ≤ 0)
  refine ⟨a,u,v,h,hu,hv,?_⟩
  intro c hc hμ
  obtain ⟨M,hm,hf⟩ := transfer (pattern u) h.pos.le hma
    (hu.profitable (by decide) h.pos hμ (mul_pos (sub_pos.mpr hma) hp).le)
    (hu.profitable (by decide) h.pos hμ (by rw [sub_self,zero_mul]))
    (start_pos (by linarith only [hμ,hc]))
  obtain ⟨Z,hz,hz'⟩ := transfer (pattern v) le_rfl h.pos
    (hv.profitable (by decide) h.pos hμ (by rw [sub_self,zero_mul]))
    (hv.profitable (by decide) h.pos hμ
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.pos.le) hn.le)) hf
  obtain ⟨w,b,hw,hb,he⟩ := violation hc hz'
  exact ⟨M,Z,hm,hz,w,b,hw,hb,he.trans_eq (norm_hilbertSum _ _).symm⟩

end WeightedHilbert.Insertion


