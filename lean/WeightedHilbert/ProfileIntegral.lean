import WeightedHilbert.ProfilePoint

/-!
# Integrating over one hundredth of the gap

The change of length cancels the factor multiplying the entropy error.
Only the original weight at the left endpoint occurs in the second term.
-/
noncomputable section
open MeasureTheory Set Filter
namespace WeightedHilbert.Profile
open Strings Stopping Regular Gap

lemma from_interval {A B C U : ℝ} {g : ℝ → ℝ}
    (hg : Integrable g) (hg₀ : ∀ᵐ z, 0 ≤ g z) (h : A < B)
    (hc : ∀ᵐ z, (z-A)/(B-A) ∈ zone → U ≤ 800*((B-A)*g z)+C) :
    U ≤ 80000*(∫ z in Ioo A B, g z)+C := by
  let L := A+(3/10)*(B-A)
  let R := A+(31/100)*(B-A)
  have ht : Icc L R ⊆ Ioo A B :=
    Icc_subset_Ioo (by dsimp [L]; linarith) (by dsimp [R]; linarith)
  have hd := sub_pos.mpr h
  have hl : volume.real (Icc L R) = (B-A)/100 := by
    rw [Real.volume_real_Icc,max_eq_left (by dsimp [L,R]; linarith)]
    dsimp [L,R]
    ring
  have hu : IntegrableOn (fun _ => U) (Icc L R) := integrableOn_const
    (hs := measure_Icc_lt_top.ne)
  have hv : IntegrableOn (fun _ => C) (Icc L R) := integrableOn_const
    (hs := measure_Icc_lt_top.ne)
  have hw := ((hg.integrableOn (s := Icc L R)).const_mul (B-A)).const_mul (800:ℝ)
  have hi := setIntegral_mono_ae_restrict hu (hw.add hv) (by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hc] with z hz hz'
    apply hz'
    rw [zone,mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd]
    exact ⟨by linarith only [show A+(3/10)*(B-A) ≤ z from hz.1],
      by linarith only [show z ≤ A+(31/100)*(B-A) from hz.2]⟩)
  simp only [Pi.add_def] at hi
  rw [integral_add hw hv,setIntegral_const,setIntegral_const,hl,
    smul_eq_mul,smul_eq_mul,integral_const_mul,integral_const_mul] at hi
  have hj : (∫ z in Icc L R, g z) ≤ ∫ z in Ioo A B, g z :=
    setIntegral_mono_set hg.integrableOn (ae_restrict_of_ae hg₀)
      (Eventually.of_forall fun _ => @ht _)
  apply le_of_mul_le_mul_left _ hd
  linarith only [hi,mul_le_mul_of_nonneg_left hj hd.le]

variable {n h : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {i j : Fin n}
  {I J : Fin h} {a D : ℝ} {m : Fin h → ℝ}

lemma integrated (p : Plan x b u a) (hi : i.val+1 = j.val)
    (hn : h ≤ 55) (hm : MassRange m) (hr : ∀ i, m i.rev = m i) (hIJ : I.val+1 = J.val)
    (h₁ : p.r i = ray m D I) (h₂ : p.l j = ray m D J.rev)
    (h₃ : ∀ t ∈ zone, Tilt (forward p.y b i) (backward p.y b j) t (right x b i)) :
    errorAt (sizeOf b u i) (sizeOf b u j) (m I) (m J) ≤
      80000*(∫ z in Ioo (p.y i) (p.y j), p.err z) + 60000*right x b i*sizeOf b u i := by
  have hij : i < j := by omega
  apply from_interval p.err_int p.err_nonneg (p.mono hij)
  filter_upwards [p.pair hij.ne] with z hz
  exact fun ht => pointwise p hi hn hm hr hIJ h₁ h₂ rfl (h₃ _ ht) hz

end WeightedHilbert.Profile
