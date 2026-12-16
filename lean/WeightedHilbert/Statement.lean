import WeightedHilbert.Compression
import WeightedHilbert.Necessary

/-!
# The literal inequality for an increasing finite list

The diagonal is removed explicitly. The weight is the minimum over
all other indices, so zero coefficients do not remove a site.
We show that this statement is equivalent to the relabelling-invariant
form used in the proof.
-/

noncomputable section
open ComplexConjugate Finset
namespace WeightedHilbert

variable {n : ℕ}

theorem others (hn : 2 ≤ n) (i : Fin n) : (univ.erase i).Nonempty := by
  haveI := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩

def spacing (hn : 2 ≤ n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (univ.erase i).inf' (others hn i) fun j => |x i - x j|

theorem nearest_spacing (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : Function.Injective x) :
    Nearest x (spacing hn x) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    apply (lt_inf'_iff _).mpr
    intro j hj
    exact abs_pos.mpr (sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1.symm))
  · intro i j hij
    exact inf'_le (fun k => |x i-x k|) (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)
  · intro i
    obtain ⟨j,hj,h⟩ := exists_mem_eq_inf' (others hn i) (fun k => |x i-x k|)
    exact ⟨j,(mem_erase.mp hj).1.symm,h.symm⟩

theorem Nearest.spacing_eq {x b : Fin n → ℝ} (h : Nearest x b) (hn : 2 ≤ n) :
    spacing hn x = b := by
  funext i
  obtain ⟨j,hij,hj⟩ := h.attains i
  apply le_antisymm
  · exact ((nearest_spacing hn h.toAdmissible.injective).sep i j hij).trans_eq hj
  · exact le_inf' _ _ fun k hk => h.sep i k (mem_erase.mp hk).1.symm

def Inequality (c : ℝ) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x → ∀ u : Fin n → ℂ,
    ‖∑ i, ∑ j ∈ univ.erase i, conj (u i) * u j / ((x i - x j : ℝ) : ℂ)‖ ≤
      c * ∑ i, ‖u i‖^2 / spacing hn x i

theorem off_diagonal (x : Fin n → ℝ) (u : Fin n → ℂ) :
    (∑ i, ∑ j ∈ univ.erase i, conj (u i)*u j / ((x i - x j : ℝ) : ℂ)) = hilbertSum x u := by
  refine sum_congr rfl fun i _ => ?_
  exact sum_erase _ (a := i) (by simp)

theorem hilbertSum_comp {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (x : ι → ℝ) (u : ι → ℂ) : hilbertSum (x ∘ e) (u ∘ e) = hilbertSum x u := by
  let f := fun i j => conj (u i)*u j / ((x i - x j : ℝ) : ℂ)
  change (∑ i, ∑ j, f (e i) (e j)) = ∑ i, ∑ j, f i j
  exact (sum_congr rfl fun i _ => e.sum_comp (f (e i))).trans
    (e.sum_comp (fun i => ∑ j, f i j))

theorem works_iff_inequality {c : ℝ} : Works c ↔ Inequality c := by
  constructor
  · intro hc n hn x hx u
    rw [off_diagonal,norm_hilbertSum]
    simpa only [W,weight,mass,Complex.normSq_eq_norm_sq] using
      hc x _ (nearest_spacing hn hx.injective) u
  · intro hc ι _ x b hb u
    rcases isEmpty_or_nonempty ι with h|h
    · simp [H,cForm,W,weight]
    obtain ⟨i⟩ := h
    obtain ⟨j,hij,_⟩ := hb.attains i
    have hn : 2 ≤ Fintype.card ι :=
      Fintype.one_lt_card_iff_nontrivial.mpr ⟨i,j,hij⟩
    obtain ⟨e,he⟩ := Compression.exists_increasing hb.toAdmissible.injective
    have hr := hc _ hn (x ∘ e) he (u ∘ e)
    rw [off_diagonal,hilbertSum_comp,norm_hilbertSum,
      (Compression.nearest_comp e hb).spacing_eq hn] at hr
    have hw : W (b ∘ e) (u ∘ e) = W b u := Compression.weight_comp e b (mass u)
    rw [← hw]
    simpa only [W,weight,mass,Complex.normSq_eq_norm_sq] using hr

theorem Works.strict_explicit {c : ℝ} (hc : Works c)
    (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x)
    {u : Fin n → ℂ} (hu : u ≠ 0) :
    ‖∑ i, ∑ j ∈ univ.erase i, conj (u i) * u j / ((x i - x j : ℝ) : ℂ)‖ <
      c * ∑ i, ‖u i‖^2 / spacing hn x i := by
  rw [off_diagonal]
  simpa only [W,weight,mass,Complex.normSq_eq_norm_sq] using
    hc.strict (nearest_spacing hn hx.injective).toAdmissible hu

end WeightedHilbert
