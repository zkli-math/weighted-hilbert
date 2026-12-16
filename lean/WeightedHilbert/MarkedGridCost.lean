import WeightedHilbert.MarkedGrid

/-!
# The cost of the four added sites

The density and the entropy are unchanged. The length and the
exterior integral have explicit formulas continuous at δ = 0.
-/
noncomputable section
open Set Filter Topology MeasureTheory
namespace WeightedHilbert.Insertion.Endpoints
open Strings

variable {n : ℕ} {δ : ℝ}

theorem interval (hn : 2 ≤ n) (hd : δ ∈ Ioo 0 σ) :
    occupied (site n δ) (radius n δ) = Ioo (-2*δ) ((n:ℝ)+1+2*δ) := by
  have hd' := hd.1
  have h₀ : 0 ≤ (n:ℝ) := by positivity
  ext y
  constructor
  · rintro ⟨i|⟨_|_,_|_⟩,hi⟩
    · have h : y ∈ occupied (grid n) (fun _ => 1) := ⟨i,hi⟩
      rw [occupied_grid (by omega),mem_Ioo] at h
      constructor <;> linarith
    all_goals simp [site,radius,abs_lt] at hi; constructor <;> linarith
  · rintro ⟨hl,hr⟩
    by_cases h₁ : y ≤ 0
    · by_cases h₂ : y ≤ -δ
      · exact ⟨.inr (false,true),by simp [site,radius,abs_lt]; constructor <;> linarith⟩
      · exact ⟨.inr (false,false),by simp [site,radius,abs_lt]; constructor <;> linarith⟩
    by_cases h₂ : (n:ℝ)+1 ≤ y
    · by_cases h₃ : (n:ℝ)+1+δ ≤ y
      · exact ⟨.inr (true,true),by simp [site,radius,abs_lt]; constructor <;> linarith⟩
      · exact ⟨.inr (true,false),by simp [site,radius,abs_lt]; constructor <;> linarith⟩
    have hs : y ∈ occupied (grid n) (fun _ => 1) := by
      rw [occupied_grid (by omega)]
      exact ⟨lt_of_not_ge h₁,lt_of_not_ge h₂⟩
    obtain ⟨j,hj⟩ := hs
    exact ⟨Sum.inl j,hj⟩

def width (n : ℕ) (δ : ℝ) : ℝ := (n:ℝ)+1+4*δ

def tails (u : Fin n → ℂ) (δ : ℝ) : ℝ :=
  ∑ i, (mass u i / (grid n i - -2*δ) + mass u i / ((n:ℝ)+1+2*δ-grid n i))

theorem length_padded (hn : 2 ≤ n) (hd : δ ∈ Ioo 0 σ) (u : Fin n → ℂ) :
    spanLength (padded hn hd u).x (padded hn hd u).b = width n δ := by
  change spanLength (site n δ) (radius n δ) = _
  rw [spanLength,interval hn hd,Real.volume_real_Ioo,
    max_eq_left (by linarith only [Nat.cast_nonneg (α := ℝ) n,hd.1])]
  unfold width
  ring

theorem exterior_padded (hn : 2 ≤ n) (hd : δ ∈ Ioo 0 σ) (u : Fin n → ℂ) :
    exterior (padded hn hd u).x (padded hn hd u).b (padded hn hd u).m = tails u δ := by
  have hh (i : Index n) : site n δ i ∈ Ioo (-2*δ) ((n:ℝ)+1+2*δ) := by
    rw [← interval hn hd]
    exact (padded hn hd u).site_mem i
  change exterior (site n δ) (radius n δ) (fill u) = _
  rw [exterior_two_tails (nearest hn hd).toAdmissible (interval hn hd)
    (fun i => (hh i).1) (fun i => (hh i).2)]
  simp [Fintype.sum_sum_type,fill,site,tails]

theorem energy_padded (hn : 2 ≤ n) (hd : δ ∈ Ioo 0 σ) (u : Fin n → ℂ) :
    energy (padded hn hd u).x (padded hn hd u).m 1 = energy (grid n) (mass u) 1 := by
  simp [padded,energy,entropy,density,pole,Fintype.sum_sum_type,fill,site,phi]

theorem tails_continuous (u : Fin n → ℂ) : ContinuousAt (tails u) 0 := by
  refine tendsto_finset_sum _ ?_
  intro i _
  have h₁ : grid n i - -2*0 ≠ 0 := by simpa using (grid_bounds i).1.ne'
  have h₂ : (n:ℝ)+1+2*0-grid n i ≠ 0 := by
    simpa using (sub_pos.mpr (grid_bounds i).2).ne'
  exact (continuousAt_const.div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) h₁).add
    (continuousAt_const.div
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).sub continuousAt_const) h₂)

theorem tails_zero (u : Fin n → ℂ) : tails u 0 = diag n u := by
  unfold tails diag
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [grid,endWeight,mul_zero,sub_zero,add_zero,add_sub_add_right_eq_sub]
  ring

end WeightedHilbert.Insertion.Endpoints
