import WeightedHilbert.FixedLower

/-!
# The sharp bound at a prescribed share

The upper bound only prescribes the first share. The lower examples
also have all of the remaining mass on blocks of the second length.
-/
noncomputable section
open Filter Topology Set
namespace WeightedHilbert.Mixture

variable {p t a μ c : ℝ} {m : ℕ} {data : Tab.Data.Files}

def boundAt (p : ℝ) : Set ℝ :=
  {c | ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x → ∀ z : Fin n → ℂ,
    part 42 hn x z = p * full hn x z → ‖hilbertSum x z‖ ≤ c * full hn x z}

theorem Balanced.strict (h : Balanced p t) (hr : Regular.verify m = true)
    (ht : Tab.Data.verify data = true) {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : StrictMono x) {z : Fin n → ℂ} (hz : z ≠ 0) (hp : part 42 hn x z = p * full hn x z) :
    ‖hilbertSum x z‖ < average p t * full hn x z := by
  classical
  have hb := nearest_spacing hn hx.injective
  rw [part_eq,full_eq] at hp
  rw [norm_hilbertSum,full_eq]
  apply (strict_nearby_of_checks hr ht h.point (by omega) hx hb z hz).trans_le
  have h₁ : tabLevel ≤ curve 43 t := (small_level.trans (h.point.digits 43 (Or.inr rfl)).1).le
  have h₂ : 0 ≤ outside (spacing hn x) z := by
    refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact le_rfl
    · exact div_nonneg (mass_nonneg z i) (hb.pos i).le
  have hs := split_weight hb.pos z
  have hb' : (1-p) * W (spacing hn x) z =
      blockWeight 43 (spacing hn x) z + outside (spacing hn x) z := by
    linarith only [hp,hs]
  rw [hp,average,add_mul,mul_assoc (1-p)]
  calc
    _ ≤ curve 42 t * (p*W (spacing hn x) z) + curve 43 t *
          blockWeight 43 (spacing hn x) z + curve 43 t * outside (spacing hn x) z :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ h₂)
    _ = _ := by rw [add_assoc,← mul_add,← hb']; ring

theorem Balanced.least (h : Balanced p t) (hr : Regular.verify m = true)
    (ht : Tab.Data.verify data = true) : IsLeast (boundAt p) (average p t) := by
  constructor
  · intro n hn x hx z hp
    by_cases he : z = 0
    · simp [he,hilbertSum,full]
    · exact (h.strict hr ht hn hx he hp).le
  · intro c hc
    by_contra! bad
    obtain ⟨n,hn,x,hx,z,_,hp,_,hg⟩ := h.example bad
    exact hg.not_ge (hc n hn x hx z hp)

/-- A single neighborhood of shares, with an exact formula on each slice. -/
theorem fixed_of_checks (h : Crossing a μ) (hr : Regular.verify m = true)
    (ht : Tab.Data.verify data = true) :
    ∀ᶠ p in 𝓝 (share a), p ∈ Ioo (0:ℝ) 1 ∧ ∃ t : ℝ, 0 < t ∧
      IsLeast (average p '' Ioi 0) (average p t) ∧ IsLeast (boundAt p) (average p t) ∧
      (∀ u, 0 < u → u ≠ t → average p t < average p u) ∧
      (∀ c, c < average p t → Insertion.ProportionalExample p c) := by
  filter_upwards [balanced_near h] with p hp
  obtain ⟨t,ht'⟩ := hp
  exact ⟨ht'.inside,t,ht'.point.pos,ht'.minimal,ht'.least hr ht,fun _ => ht'.unique,
    fun _ => ht'.example⟩

end WeightedHilbert.Mixture
