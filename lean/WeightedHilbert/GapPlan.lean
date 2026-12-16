import WeightedHilbert.GapTests

/-!
# A stopping rule which retains the loss on the original gaps
-/
noncomputable section
namespace WeightedHilbert.Gap
open Strings Stopping Finset
open scoped Classical

variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ} {f : Tab.Data.Files}

structure Plan (x b : Fin n → ℝ) (u : Fin n → ℂ) (a : ℝ) where
  y : Fin n → ℝ
  z : Fin n → ℝ
  r : Fin n → Ray
  l : Fin n → Ray
  mono : StrictMono y
  spaced : Nearest y b
  closed : ClosedGaps n z b
  middle : Partial x b y r l
  move : energy x (mass u) 0 ≤ energy y (mass u) 0
  model : Pairs (Boundary.actual a) b a id (forward z b) (backward z b) r l
  use : Tests y b (envelope a) (newR x b r l) (newL x b r l) (forward y b) (backward y b)
  prices : ∀ i, (newR x b r l i).T + (newL x b r l i).T ≤ 2*Real.pi*rate x b a i

theorem plan_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (ha : TestPoint a) (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b)
    (u : Fin n → ℂ) : Nonempty (Plan x b u a) := by
  obtain ⟨z,hz,hzb,hc,_⟩ :=
    Compression.exists_closed phaseIdentity phaseMaximum hx hb (mass_nonneg u)
  have hs := ratios hz hzb hc
  have hg : Ratios 2 2 (forward z b) (backward z b) :=
    ⟨hs.right,hs.left,hs.site,hs.edge,fun _ _ h => absurd h (by unfold Strings.Small; decide),
      fun _ _ h => absurd h (by unfold Strings.Small; decide)⟩
  obtain ⟨r,l,h,hl,hp⟩ := local_bound ha hb.pos (fun _ => models_of_checks ha hr ht)
    (Tab.Data.sound ht ha).2.2 n hn 2 2 _ _ id hg (full_placement hc)
  obtain ⟨y,hy,hyb,he,hg'⟩ := Compression.exists_shortened phaseIdentity phaseMaximum hx hb
    (mass_nonneg u) (target x b r l)
    (fun i j _ => size_range (Compression.max_le_gap hx hb.toAdmissible (by omega)))
  exact ⟨⟨y,z,r,l,hy,hyb,hc,hg',he,hp,
    tests hx hb.toAdmissible hc hg' (Boundary.M₂_nonneg ha) h hp,
    fun i => budget_rate hx hb.toAdmissible ha i (h.budget i) (hl i)⟩⟩

theorem price_total (h : Crossing a μ) (x b : Fin n → ℝ) (u : Fin n → ℂ) :
    2 * Real.pi * (∑ i, rate x b a i * (mass u i / b i)) =
     2 * Real.pi * (μ * W b u - (μ-tabLevel)/2 * outside b u) -
       (1/1000000)*total x b u := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  rw [total,outside,W,weight,mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,
    mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [rate, h.at_min,← mul_assoc, mul_sub, mul_div_cancel₀ _ hp,active_iff,siteLevel]
  by_cases h₁ : InteriorLength b i 42
  · rw [if_pos h₁, if_pos (Or.inl h₁),h.left]; ring
  rw [if_neg h₁]
  by_cases h₂ : InteriorLength b i 43
  · rw [if_pos h₂,if_pos (Or.inr h₂),h.right]; ring
  rw [if_neg h₂,if_neg (not_or.mpr ⟨h₁,h₂⟩)]
  ring

theorem strict_of_plan (h : Crossing a μ) (hx : StrictMono x) (hu : u ≠ 0)
    (p : Plan x b u a) :
    2*Real.pi*|H x u| + 1/1000000 * total x b u <
      2*Real.pi*(μ * W b u - (μ-tabLevel)/2 * outside b u) := by
  have he := Stopping.energy_locally p.mono p.spaced.toAdmissible p.use
    (mass_nonneg u) (exists_mass_pos hu) p.prices
  have hi := (abs_H_le_energy phaseIdentity phaseMaximum hx.injective u).trans_lt
    (p.move.trans_lt he)
  have ht := mul_lt_mul_of_pos_left hi (show (0:ℝ) < 2*Real.pi by positivity)
  rw [price_total h] at ht
  exact lt_sub_iff_add_lt.mp ht

theorem estimate (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b) (hu : u ≠ 0) :
    2*Real.pi*|H x u| + 1/1000000 * total x b u <
      2*Real.pi*(answer * W b u - (answer-tabLevel)/2 * outside b u) := by
  obtain ⟨a,h⟩ := crossing_exists
  obtain ⟨p⟩ := plan_of_checks hr ht h.test hn hx hb u
  exact strict_of_plan h hx hu p

end WeightedHilbert.Gap
