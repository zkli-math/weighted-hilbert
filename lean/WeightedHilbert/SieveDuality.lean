import WeightedHilbert.SieveTransfer
import Mathlib.Algebra.Order.Round

/-!
# Duality for the weighted large sieve

The two estimates are equivalent by completing squares on each side
of a bilinear expression. The denominators below are allowed to vary
with the frequency.
-/

noncomputable section
open Real ComplexConjugate
namespace WeightedHilbert.Sieve
open Dirichlet

variable {ι : Type} [Fintype ι] {x b : ι → ℝ} {N : ℕ} {A τ : ℝ}

structure NearestMod (x b : ι → ℝ) : Prop extends Circular x b where
  attains : ∀ i, ∃ j, i ≠ j ∧ ∃ k : ℤ, |x i - x j + k| = b i

theorem nearest_exists [Nontrivial ι] (hb : Circular x b) :
    ∃ d, NearestMod x d ∧ ∀ i, b i ≤ d i := by
  classical
  have ne (i : ι) : (Finset.univ.erase i).Nonempty := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
  let d := fun i => (Finset.univ.erase i).inf' (ne i) fun j =>
    |x i - x j - round (x i-x j)|
  have ge (i : ι) : b i ≤ d i := by
    apply Finset.le_inf'
    intro j hj
    simpa only [Int.cast_neg,← sub_eq_add_neg] using
      hb.sep i j (Finset.mem_erase.mp hj).1.symm (-round (x i-x j))
  refine ⟨d,⟨⟨fun i => (hb.pos i).trans_le (ge i),?_,?_⟩,?_⟩,ge⟩
  · intro i
    obtain ⟨j,hj⟩ := ne i
    exact (Finset.inf'_le (fun j => |x i-x j-round (x i-x j)|) hj).trans
      ((abs_sub_round _).trans (by norm_num))
  · intro i j hij k
    apply le_trans (Finset.inf'_le (fun j => |x i-x j-round (x i-x j)|)
      (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩))
    simpa using round_le (x i-x j) (-k)
  · intro i
    obtain ⟨j,hj,h⟩ := Finset.exists_mem_eq_inf' (ne i) (fun j =>
      |x i-x j-round (x i-x j)|)
    exact ⟨j,(Finset.mem_erase.mp hj).1.symm,-round (x i-x j),by
      rw [Int.cast_neg,← sub_eq_add_neg];exact h.symm⟩

def D (A τ : ℝ) (N : ℕ) (b : ι → ℝ) (i : ι) := (N:ℝ) - τ + A / b i

def fourier (x : ι → ℝ) (a : Fin N → ℂ) (i : ι) : ℂ :=
  ∑ k, a k * Complex.exp (Complex.I * ((P*k.val:ℝ):ℂ) * (x i:ℂ))

def cost (d : ι → ℝ) (u : ι → ℂ) := ∑ i, d i * mass u i

def Primal (A τ : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x b : ι → ℝ), NearestMod x b →
    ∀ (N : ℕ), 0 < N → ∀ a : Fin N → ℂ,
      W (D A τ N b) (fourier x a) ≤ total a

omit [Fintype ι] in
theorem D_pos (ha : 0 < A) (ht : τ ≤ 1) (hn : 0 < N) (hb : Circular x b) (i : ι) :
    0 < D A τ N b i := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (ht.trans h)) (div_pos ha (hb.pos i))

theorem cost_D (A τ : ℝ) (N : ℕ) (b : ι → ℝ) (u : ι → ℂ) :
    cost (D A τ N b) u = ((N:ℝ) - τ)*total u + A * W b u := by
  simp only [cost,D,total,W,weight,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def analyze (x : ι → ℝ) (N : ℕ) (u : ι → ℂ) (k : Fin N) : ℂ :=
  ∑ i, rotate x u (P*k.val) i

theorem analyze_total (x : ι → ℝ) (N : ℕ) (u : ι → ℂ) :
    total (analyze x N u) = sample x u N :=
  Fin.sum_univ_eq_sum_range (fun k => energyAt x u (P*k)) _

theorem bilinear (x : ι → ℝ) (a : Fin N → ℂ) (u : ι → ℂ) :
    ∑ i, u i * fourier x a i = ∑ k, a k * analyze x N u k := by
  simp only [fourier,analyze,Finset.mul_sum,rotate]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

lemma young (u v : ℂ) {d : ℝ} (hd : 0 < d) :
    2*(u*v).re ≤ d*Complex.normSq u + Complex.normSq v / d := by
  rw [Complex.mul_re,Complex.normSq_apply,Complex.normSq_apply]
  field_simp
  nlinarith only [sq_nonneg (d*u.re-v.re),sq_nonneg (d*u.im+v.im)]

lemma sum_young (u v : ι → ℂ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    2*(∑ i, u i*v i).re ≤ cost d u + W d v := by
  rw [Complex.re_sum,Finset.mul_sum,cost,W,weight,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => young _ _ (hd i)

theorem duality (x : ι → ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) (N : ℕ) :
    (∀ a : Fin N → ℂ, W d (fourier x a) ≤ total a) ↔
    ∀ u : ι → ℂ, sample x u N ≤ cost d u := by
  constructor
  · intro h u
    let w := analyze x N u
    let a := fun k => conj (w k)
    have ht : total a = sample x u N := by rw [total,mass_conj];exact analyze_total _ _ _
    have hh := sum_young u (fourier x a) hd
    have he : (∑ k, a k * analyze x N u k).re = sample x u N := by
      simp only [a,w,← Complex.normSq_eq_conj_mul_self,Complex.re_sum,Complex.ofReal_re]
      exact analyze_total _ _ _
    rw [bilinear,he] at hh
    linarith only [hh,h a,ht]
  · intro h a
    let u := fun i => conj (fourier x a i) / (d i:ℂ)
    have hc : cost d u = W d (fourier x a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [u,mass]
      rw [Complex.normSq_div,Complex.normSq_conj,
        Complex.normSq_ofReal]
      field_simp [hd i]
    have hs : (∑ i, u i * fourier x a i).re = W d (fourier x a) := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [u]
      rw [div_mul_eq_mul_div,← Complex.normSq_eq_conj_mul_self,Complex.div_ofReal_re,
        Complex.ofReal_re]
      rfl
    have hh := sum_young a (analyze x N u) (fun _ => zero_lt_one)
    have he : cost (fun _ => 1) a = total a := by simp [cost,total]
    have hw : W (fun _ => 1) (analyze x N u) = sample x u N := by
      simp only [W,weight,div_one]
      exact analyze_total _ _ _
    rw [← bilinear,hs,he,hw] at hh
    linarith only [hh,h u,hc]


theorem primal_of_upper (ha : 0 < A) (ht : τ ≤ 1) (h : Upper A τ) :
    Primal A τ := by
  intro I _ x b hb N hn
  apply (duality x (D_pos ha ht hn hb.toCircular) N).mpr
  intro u
  rw [cost_D]
  exact h x b hb.toCircular u N hn

private theorem singleton_sample [Subsingleton ι] (x : ι → ℝ) (u : ι → ℂ) (n : ℕ) :
    sample x u n = n * total u := by
  have he (t : ℝ) : energyAt x u t = total u := by
    rcases isEmpty_or_nonempty ι with h|h
    · simp [energyAt,total]
    · obtain ⟨i⟩ := h
      have hs : ∀ f : ι → ℂ, ∑ j, f j = f i :=
        fun f => Fintype.sum_eq_single i (fun j hj => (hj (Subsingleton.elim j i)).elim)
      rw [energyAt,hs]
      have hsum : total u = mass u i :=
        Fintype.sum_eq_single i (fun j hj => (hj (Subsingleton.elim j i)).elim)
      rw [hsum,← rotate_mass x u t]
      rfl
  simp [sample,he]

theorem upper_of_primal (ha : 0 < A) (ht : τ ≤ 1) (ht' : 0 ≤ τ) (h : Primal A τ) :
    Upper A 0 := by
  intro I _ x b hb u N hn
  rw [sub_zero]
  rcases subsingleton_or_nontrivial I with hi | hi
  · rw [singleton_sample]
    exact le_add_of_nonneg_right (mul_nonneg ha.le
      (Finset.sum_nonneg fun i _ => div_nonneg (mass_nonneg u i) (hb.pos i).le))
  obtain ⟨d,hd,hle⟩ := nearest_exists hb
  have hh := (duality x (D_pos ha ht hn hd.toCircular) N).mp (h x d hd N hn) u
  rw [cost_D] at hh
  exact hh.trans (add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_self _ ht') (total_nonneg u))
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_left (mass_nonneg u i) (hb.pos i) (hle i)) ha.le))

/-- The same optimal coefficient works for every shift from zero to one,
including the two usual conventions N and N−1. -/
theorem primal_iff (ha : 0 < A) (ht : τ ≤ 1) (ht' : 0 ≤ τ) :
    Primal A τ ↔ Works (π*A) := by
  refine ⟨fun h => Upper.works (upper_of_primal ha ht ht' h),fun h => ?_⟩
  apply primal_of_upper ha ht
  intro I _ x b hx u N hn
  exact (upper_iff.mpr h x b hx u N hn).trans (add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_sub_left ht _) (total_nonneg u)) le_rfl)

end WeightedHilbert.Sieve

