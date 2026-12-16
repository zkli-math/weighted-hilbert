import WeightedHilbert.InteriorAssignments
import WeightedHilbert.Verification
import WeightedHilbert.StoppingStrict

/-!
# Localization of the weighted mass

At the two free ends of the list we can use label 2. No comparison
across a cut is needed there. This ensures that every regular string
is separated from both ends by genuine cuts. The smaller budget on
all remaining sites survives summation and compression.
-/
noncomputable section
open MeasureTheory
namespace WeightedHilbert
open Stopping Strings

variable {n m : ℕ} {x b : Fin n → ℝ} {a c : ℝ} {E : Ends} {f : Tab.Data.Files}

/-- Only the nonnegativity of the reserve is needed at an external end. -/
theorem Boundary.M₂_nonneg (h : TestPoint a) : 0 ≤ (Boundary.actual a).M 2 := by
  change 0 ≤ Boundary.factor a * (((58246076286434 : ℚ) : ℝ) / 10^13)
  exact mul_nonneg (zero_le_one.trans (Boundary.one_le h)) (by positivity)

/-- Keep the allowance at each site throughout the entropy estimate. -/
theorem Stopping.energy_locally (hx : StrictMono x) (hb : Admissible x b)
    {r l : Fin n → Ray} {p q : Fin n → ℝ} (ht : Tests x b c r l p q)
    {m : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i) (hp : ∃ i, 0 < m i) {C : Fin n → ℝ}
    (hs : ∀ j, (r j).T + (l j).T ≤ 2 * Real.pi * C j) :
    energy x m 0 < ∑ i, C i * (m i / b i) := by
  have hπ : (0:ℝ) < 2 * Real.pi := by positivity
  have hE := entropy_integrable phaseIdentity phaseMaximum hx.injective hm le_rfl
  apply (mul_lt_mul_iff_right₀ hπ).mp
  refine (strict_schur hx hb.pos ht.goodR ht.goodL hm hp hE).trans_le ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := (site_bound hx hb ht j).trans (hs j)
  rw [mul_comm (b j)] at hj
  have hc := (le_div_iff₀ (hb.pos j)).mpr hj
  refine (mul_le_mul_of_nonneg_left hc (hm j)).trans_eq ?_
  ring

/-- Mass off the union of the interior strings of lengths 42 and 43. -/
def outside (b : Fin n → ℝ) (u : Fin n → ℂ) : ℝ := by
  classical
  exact ∑ i, if ActiveBlock b i then 0 else mass u i / b i

def blockWeight (k : ℕ) (b : Fin n → ℝ) (u : Fin n → ℂ) : ℝ := by
  classical
  exact ∑ i, if InteriorLength b i k then mass u i / b i else 0

lemma active_iff (i : Fin n) :
    ActiveBlock b i ↔ InteriorLength b i 42 ∨ InteriorLength b i 43 := by
  constructor
  · rintro ⟨m,(rfl|rfl),hm⟩
    · exact Or.inl hm
    · exact Or.inr hm
  · rintro (hm|hm)
    · exact ⟨42,Or.inl rfl,hm⟩
    · exact ⟨43,Or.inr rfl,hm⟩

theorem split_weight (hp : ∀ i, 0 < b i) (u : Fin n → ℂ) :
    W b u = blockWeight 42 b u + blockWeight 43 b u + outside b u := by
  classical
  rw [W,weight,blockWeight,blockWeight,outside,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h₁ : InteriorLength b i 42
  · have h₂ : ¬ InteriorLength b i 43 := fun h => absurd (h₁.unique hp h) (by decide)
    simp [active_iff,h₁,h₂]
  · by_cases h₂ : InteriorLength b i 43 <;> simp [active_iff,h₁,h₂]

theorem refined_bound (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b)
    (u : Fin n → ℂ) (hu : u ≠ 0) (hτ : TestPoint a) (hM : 0 ≤ E.M 2)
    (reg : (∃ i, Interior b i) → Regular.AllModels E a) (tab : TableCertificate E tabLevel) :
    |H x u| < ∑ i, siteLevel b a i * (mass u i / b i) := by
  classical
  obtain ⟨z,hz,hzb,hc,hle⟩ :=
    Compression.exists_closed phaseIdentity phaseMaximum hx hb (mass_nonneg u)
  have hr := ratios hz hzb hc
  have hg : Ratios 2 2 (forward z b) (backward z b) :=
    ⟨hr.right,hr.left,hr.site,hr.edge,fun _ _ hs => absurd hs (by unfold Strings.Small; decide),
       fun _ _ hs => absurd hs (by unfold Strings.Small; decide)⟩
  obtain ⟨r,l,h,hl,_⟩ := local_bound hτ hb.pos reg tab n hn 2 2 _ _ id hg (full_placement hc)
  have ht : Tests z b (envelope a) r l (forward z b) (backward z b) := by
    refine ⟨h.goodR,h.goodL,h.budget,?_,?_,?_⟩
    · intro i hi
      exact ⟨forward_end hi,sub_nonneg.mp (hM.trans (h.right i hi).1.reserve)⟩
    · intro i hi
      exact ⟨backward_end hi,sub_nonneg.mp (hM.trans (h.left i hi).1.reserve)⟩
    · exact fun i j hij => ⟨forward_eq hij,backward_eq hij,h.next i j hij⟩
  have he : ∀ i, (r i).T + (l i).T ≤ 2*Real.pi*siteLevel b a i := hl
  exact (abs_H_le_energy phaseIdentity phaseMaximum hx.injective u).trans_lt
    (hle.trans_lt (Stopping.energy_locally hz hzb.toAdmissible ht (mass_nonneg u)
      (exists_mass_pos hu) he))

/-- A one-parameter family of estimates, valid in the same neighborhood
of the crossing for all numbers of sites and all coefficients. -/
theorem strict_nearby_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (ha : TestPoint a) (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b) (u : Fin n → ℂ)
    (hu : u ≠ 0) :
    |H x u| < curve 42 a * blockWeight 42 b u + curve 43 a * blockWeight 43 b u +
      tabLevel * outside b u := by
  classical
  have cert := certificates_of_checks ha hr ht
  refine (refined_bound hn hx hb u hu ha (Boundary.M₂_nonneg ha)
    (fun _ => models_of_checks ha hr ht) cert.table).trans_eq ?_
  rw [blockWeight,blockWeight,outside,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h₁ : InteriorLength b i 42
  · have h₂ : ¬ InteriorLength b i 43 := fun h => absurd (h₁.unique hb.pos h) (by decide)
    simp [active_iff,siteLevel,h₁,h₂]
  · by_cases h₂ : InteriorLength b i 43 <;> simp [active_iff,siteLevel,h₁,h₂]

theorem nearby_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (ha : TestPoint a) (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b) (u : Fin n → ℂ) :
    |H x u| ≤ curve 42 a * blockWeight 42 b u + curve 43 a * blockWeight 43 b u +
      tabLevel * outside b u := by
  by_cases hu : u = 0
  · simp [hu,H,cForm,blockWeight,outside]
  · exact (strict_nearby_of_checks hr ht ha hn hx hb u hu).le

/-- The two checks imply a quantitative estimate on every list. -/
theorem concentration_of_checks (hr : Regular.verify m = true) (ht : Tab.Data.verify f = true)
    (hn : 1 ≤ n) (hx : StrictMono x) (hb : Nearest x b) (u : Fin n → ℂ) :
    |H x u| ≤ answer * W b u - (answer - tabLevel) * outside b u := by
  obtain ⟨a,h⟩ := crossing_exists
  refine (nearby_of_checks hr ht h.test hn hx hb u).trans_eq ?_
  rw [h.left,h.right,split_weight hb.pos u]
  ring

/-- If all lengths 33 to 55 are absent only the ordinary check is needed. -/
theorem no_interior_of_check (ht : Tab.Data.verify f = true) (hn : 1 ≤ n)
    (hx : StrictMono x) (hb : Nearest x b) (hempty : ∀ i, ¬ Interior b i) (u : Fin n → ℂ) :
    |H x u| ≤ tabLevel * W b u := by
  obtain ⟨a,h⟩ := crossing_exists
  by_cases hu : u = 0
  · simp [hu,H,cForm,W,weight]
  refine (refined_bound hn hx hb u hu h.test (Boundary.M₂_nonneg h.test)
    (fun ⟨i,hi⟩ => (hempty i hi).elim) (Tab.Data.sound ht h.test).2.2).le.trans_eq ?_
  rw [W,weight,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₀ (k) : ¬ InteriorLength b i k := fun h => hempty i ⟨k,h⟩
  simp only [siteLevel,if_neg (h₀ _)]

end WeightedHilbert
