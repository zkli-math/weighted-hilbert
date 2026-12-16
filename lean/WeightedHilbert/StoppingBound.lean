import WeightedHilbert.StoppingInduction

/-!
# Lemma 6.1 and the upper bound on compressed configurations

The last theorem takes the explicit existence of the two tests on
each gap as a hypothesis. The proof of those assignments is separate.
-/
noncomputable section
open MeasureTheory
namespace WeightedHilbert.Stopping

variable {n : ℕ} {x b p q : Fin n → ℝ} {r l : Fin n → Ray} {c : ℝ}

lemma strictMono_reflect (hx : StrictMono x) :
    StrictMono (fun i : Fin n => -x i.rev) := by
  intro i j hij
  exact neg_lt_neg (hx (Fin.rev_lt_rev.mpr hij))

lemma admissible_reflect (hb : Admissible x b) :
    Admissible (fun i : Fin n => -x i.rev) (fun i => b i.rev) := by
  refine ⟨fun i => hb.pos _, fun i j hij => ?_⟩
  have hh : i.rev ≠ j.rev := by
    intro h
    apply hij
    simpa using congrArg Fin.rev h
  rw [neg_sub_neg, abs_sub_comm]
  exact hb.sep _ _ hh

lemma Tests.reflect (ht : Tests x b c r l p q) :
    Tests (fun i => -x i.rev) (fun i => b i.rev) c (fun i => l i.rev) (fun i => r i.rev)
      (fun i => q i.rev) (fun i => p i.rev) := by
  refine ⟨fun i => ht.goodL i.rev, fun i => ht.goodR i.rev, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [add_comm]
    exact ht.budget i.rev
  · intro i hi
    exact ht.leftEnd i.rev (by rw [Fin.val_rev]; omega)
  · intro i hi
    exact ht.rightEnd i.rev (by rw [Fin.val_rev]; omega)
  · intro i j hij
    have he : j.rev.val + 1 = i.rev.val := by rw [Fin.val_rev, Fin.val_rev]; omega
    obtain ⟨hp,hq,hf,ht',hf',ht''⟩ := ht.next j.rev i.rev he
    rw [neg_sub_neg]
    exact ⟨hq,hp,hf',ht'',hf,ht'⟩

/-- The normalized integral for a single site is bounded by its two allowances. -/
theorem site_bound (hx : StrictMono x) (hb : Admissible x b)
    (ht : Tests x b c r l p q) (j : Fin n) :
    b j * (∫ y, siteCharge x b r l p q j y / (y - x j)^2) ≤ (r j).T + (l j).T := by
  have hR := right_bound hx hb ht j
  have hL := right_bound (strictMono_reflect hx) (admissible_reflect hb) ht.reflect j.rev
  simp only [Fin.rev_rev] at hL
  rw [(cost_integral hx hb.pos ht.goodR ht.goodL j).2, mul_add, mul_add,
    mul_div_cancel₀ _ (hb.pos j).ne']
  linarith

/-- Lemma 6.1 in the entropy form, prior to the phase comparison. -/
theorem energy_bound (hx : StrictMono x) (hb : Admissible x b)
    (ht : Tests x b c r l p q) {m : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hE : Integrable (entropy x m 0)) :
    energy x m 0 ≤ c * weight b m := by
  have hC := site_subprobability hx hb.pos ht.goodR ht.goodL
  have hI := fun j => (cost_integral hx hb.pos ht.goodR ht.goodL j).1
  have hπ : (0:ℝ) < 2 * Real.pi := by positivity
  apply (mul_le_mul_iff_right₀ hπ).mp
  refine (schur x m hm (siteCharge x b r l p q) hE hC hI).trans ?_
  rw [weight, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := (site_bound hx hb ht j).trans (ht.budget j)
  rw [mul_comm (b j)] at hj
  have hc := (le_div_iff₀ (hb.pos j)).mpr hj
  refine (mul_le_mul_of_nonneg_left hc (hm j)).trans_eq ?_
  ring

/-- The absolute Hilbert form bound in the statement of Lemma 6.1. -/
theorem two_tests (hid : PhaseIdentity) (hmax : PhaseMaximum) (hx : StrictMono x)
    (hb : Admissible x b) (ht : Tests x b c r l p q) (u : Fin n → ℂ) :
    |H x u| ≤ c * W b u :=
  (abs_H_le_energy hid hmax hx.injective u).trans
    (energy_bound hx hb ht (mass_nonneg u)
      (entropy_integrable hid hmax hx.injective (mass_nonneg u) le_rfl))

/-- Uniform form of the reduction. There is no bound on the number of sites. -/
theorem compressedBound (hid : PhaseIdentity) (hmax : PhaseMaximum)
    (ha : Assignments c) : CompressedBound c := by
  intro n x b hx hb hc m hm
  obtain ⟨r,l,p,q,ht⟩ := ha n x b hx hb hc
  exact energy_bound hx hb.toAdmissible ht hm (entropy_integrable hid hmax hx.injective hm le_rfl)

end WeightedHilbert.Stopping
