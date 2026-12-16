import WeightedHilbert.Dirichlet

/-!
# The weighted large sieve

We use angular time, so consecutive samples are spaced by 2π. The
spacing condition is invariant under translating each frequency by
any integer. Allowing smaller positive radii is convenient.
-/

noncomputable section
open Real MeasureTheory
namespace WeightedHilbert.Sieve
open Dirichlet

def P : ℝ := 2 * π

theorem P_pos : 0 < P := by unfold P; positivity

variable {ι : Type} [Fintype ι] {x b : ι → ℝ}

/-- For two or more frequencies the middle condition follows from the last.
For a singleton we also account for its own nearest translate by 1. -/
structure Circular (x b : ι → ℝ) : Prop where
  pos : ∀ i, 0 < b i
  unit : ∀ i, b i ≤ 1
  sep : ∀ i j, i ≠ j → ∀ k : ℤ, b i ≤ |x i - x j + k|

def total (u : ι → ℂ) : ℝ := ∑ i, mass u i

theorem total_nonneg (u : ι → ℂ) : 0 ≤ total u :=
  Finset.sum_nonneg fun i _ => mass_nonneg u i

def sample (x : ι → ℝ) (u : ι → ℂ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, energyAt x u (P*k)

/-- A one-sided hypothesis in the sharpness argument. The weaker form
with N in place of N-1 suffices here. -/
def Upper (A τ : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x b : ι → ℝ), Circular x b →
    ∀ (u : ι → ℂ) (N : ℕ), 0 < N →
      sample x u N ≤ (N - τ)*total u + A * W b u

/-- The two-sided estimate has a saving of one at both ends. -/
def Both (A : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x b : ι → ℝ), Circular x b →
    ∀ (u : ι → ℂ) (N : ℕ), 0 < N →
      |sample x u N - N*total u| + total u ≤ A * W b u

/-- Upper estimate for continuous mean squares with arbitrary real frequencies. -/
def MeanUpper (C : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x b : ι → ℝ), Admissible x b →
    ∀ (u : ι → ℂ) (T : ℝ), 0 < T →
      (∫ t in (0:ℝ)..T, energyAt x u t) ≤ T * total u + 2*C*W b u

theorem Both.upper {A : ℝ} (h : Both A) : Upper A 1 := by
  intro I _ x b hb u N hN
  linarith only [h x b hb u N hN, le_abs_self (sample x u N - N*total u)]

theorem Upper.weaken {A τ : ℝ} (h : Upper A τ) (ht : 0 ≤ τ) : Upper A 0 := by
  intro I _ x b hb u N hN
  exact (h x b hb u N hN).trans (add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_sub_left ht _)
      (total_nonneg u)) le_rfl)

theorem continuous_energy (x : ι → ℝ) (u : ι → ℂ) :
    Continuous (energyAt x u) := by unfold energyAt rotate; fun_prop

omit [Fintype ι] in
theorem rotate_rotate (x : ι → ℝ) (u : ι → ℂ) (s t : ℝ) :
    rotate x (rotate x u s) t = rotate x u (s+t) := by
  funext i
  rw [rotate,rotate,rotate,mul_assoc,← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem shifted_energy (x : ι → ℝ) (u : ι → ℂ) (s t : ℝ) :
    energyAt x (rotate x u s) t = energyAt x u (s+t) := by
  unfold energyAt
  rw [rotate_rotate]

theorem total_rotate (x : ι → ℝ) (u : ι → ℂ) (t : ℝ) :
    total (rotate x u t) = total u := by rw [total,rotate_mass,total]

theorem weight_rotate (x b : ι → ℝ) (u : ι → ℂ) (t : ℝ) :
    W b (rotate x u t) = W b u := by rw [W,rotate_mass,W]

theorem mean_interval (hb : Admissible x b) (u : ι → ℂ) (l r : ℝ) :
    (∫ t in l..r, energyAt x u t) - (r-l) * total u =
      H x (rotate x u r) - H x (rotate x u l) := by
  have h := continuous_energy x u
  have he := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 l (μ := volume)) (h.intervalIntegrable l r)
  unfold total
  linarith only [he,mean_square hb.injective u l,mean_square hb.injective u r]

theorem mean_bound {c : ℝ} (hc : Works c) (hb : Admissible x b)
    (u : ι → ℂ) (l r : ℝ) :
    |(∫ t in l..r, energyAt x u t) - (r-l) * total u| ≤ 2*c*W b u := by
  rw [mean_interval hb]
  have he (z : ℝ) : |H x (rotate x u z)| ≤ c * W b u := by
    simpa only [weight_rotate] using (works_iff_aux.mp hc x b hb (rotate x u z))
  exact (abs_sub _ _).trans ((add_le_add (he r) (he l)).trans_eq (by ring))

/-- The grid 0,1,...,m-1. -/
def nodes (m : ℕ) (k : Fin m) : ℝ := k.val

omit [Fintype ι] in
theorem translated (hb : Circular x b) (m : ℕ) :
    Admissible (fun z : ι × Fin m => x z.1 + nodes m z.2) (fun z => b z.1) := by
  refine ⟨fun z => hb.pos z.1,?_⟩
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  change b i ≤ |x i + nodes m k - (x j + nodes m l)|
  have hZ : x i + nodes m k - (x j + nodes m l) = x i - x j + ((k.val-l.val:ℤ):ℝ) := by
    unfold nodes
    push_cast
    ring
  rw [hZ]
  by_cases e : i = j
  · subst j
    have hd : (k.val:ℤ) ≠ l.val := by
      rintro e
      exact h (by rw [Fin.ext (Int.ofNat_injective e)])
    rw [sub_self,zero_add]
    exact (hb.unit i).trans (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hd))
  · exact hb.sep i j e _

theorem nodes_admissible (m : ℕ) : Admissible (nodes m) (fun _ => 1) := by
  refine ⟨fun _ => zero_lt_one,fun k l h => ?_⟩
  have hd : (k.val:ℤ) ≠ l.val := by
    intro e
    exact h (Fin.ext (Int.ofNat_injective e))
  unfold nodes
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hd)

end WeightedHilbert.Sieve
