import WeightedHilbert.Theorems
import WeightedHilbert.Degree
import WeightedHilbert.Hundred
import WeightedHilbert.Irreducible
import WeightedHilbert.NumberField

/-!
# The statement in the notation of the preprint

All the definitions required to read the two main theorems are below.
The point indexed by j : Fin n in the formalization has number j+1 in
the paper. The factor i has modulus one and disappears inside a norm.

The results about Cstar in this file use the two evaluations in Verified.
The independent assertions about the minimax value are in Core, Degree,
Hundred, Isolation and NumberField.
-/
noncomputable section
open ComplexConjugate Finset Set IntermediateField Filter Topology
namespace WeightedHilbert.Paper

/-- The off-diagonal sum, with both orders of each pair. -/
def sumOff {n : ℕ} (x : Fin n → ℝ) (u : Fin n → ℂ) : ℂ :=
  ∑ j, ∑ k ∈ univ.erase j, conj (u j) * u k / ((x j - x k : ℝ) : ℂ)

/-- Every other point enters the minimum, including points of zero mass. -/
def b {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  (univ.erase j).inf' (others hn j) fun k => |x j - x k|

def admissibleConstants : Set ℝ :=
  {c | ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x → ∀ u : Fin n → ℂ,
    ‖sumOff x u‖ ≤ c * ∑ j, ‖u j‖^2 / b hn x j}

def Cstar : ℝ := sInf admissibleConstants

/-- The expression being maximized on a unit progression. -/
def value (n : ℕ) (t : ℝ) (u : Fin n → ℂ) : ℝ :=
  (Complex.I * sumOff (fun j => (j.val:ℝ) + 1) u).re +
  t * (∑ j, (1/((j.val:ℝ)+1) + 1/((n:ℝ)-j.val)) * ‖u j‖^2) +
  ‖∑ j, u j‖^2 / (t * ((n:ℝ)+1))

def f (n : ℕ) (t : ℝ) : ℝ :=
  sSup (value n t '' {u | ∑ j, ‖u j‖^2 = 1})

theorem value_eq (n : ℕ) (t : ℝ) : value n t = model n t := by
  funext u
  have ho : sumOff (fun j => (j.val:ℝ)+1) u = hilbertSum (grid n) u :=
    off_diagonal (grid n) u
  unfold value
  rw [ho]
  simp only [model,H,cForm,diag,endWeight,mass,Complex.normSq_eq_norm_sq,
    hilbertSum, Finset.mul_sum, ← mul_div_assoc, ← mul_assoc]

theorem f_eq (n : ℕ) : f n = curve n := by
  funext t
  simp only [f, curve, vectors, value_eq, mass, Complex.normSq_eq_norm_sq]

theorem maximum_attained {n : ℕ} (hn : 0 < n) (t : ℝ) :
    IsGreatest (value n t '' {u | ∑ j, ‖u j‖^2 = 1}) (f n t) := by
  obtain ⟨u,hu,he,hm⟩ := curve_attained hn t
  rw [f_eq,value_eq,show {w : Fin n → ℂ | ∑ j, ‖w j‖^2 = 1} = vectors n by
    simp only [vectors,mass,Complex.normSq_eq_norm_sq]]
  exact ⟨⟨u,hu,he.symm⟩, by rintro _ ⟨v,hv,rfl⟩; exact hm v hv⟩

theorem Cstar_eq : Cstar = answer := sharp_constant.csInf_eq

/-- Theorem 1.1. In particular the infimum is a minimum. -/
theorem main :
    IsLeast admissibleConstants Cstar ∧
    (315811334913780376569 : ℝ) / 10^20 < Cstar ∧
    Cstar < 315811334913780376570 / 10^20 ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x → ∀ u : Fin n → ℂ, u ≠ 0 →
      ‖sumOff x u‖ < Cstar * ∑ j, ‖u j‖^2 / b hn x j := by
  rw [Cstar_eq]
  exact ⟨sharp_constant,answer_decimal.1,answer_decimal.2,weighted_hilbert⟩

/-- Theorem 1.2. The parameter is unique and the active lengths are exactly 42 and 43. -/
theorem exact :
    Cstar = sInf ((fun t => max (f 42 t) (f 43 t)) '' Ioi 0) ∧
    (∃! a : ℝ, 0 < a ∧ max (f 42 a) (f 43 a) = Cstar) ∧
    (∃ a : ℝ, 0 < a ∧
      |a - 0.9644941894941220982833938745136211430401| < 1/10^35 ∧
      IsAlgebraic ℚ a ∧ (minpoly ℚ a).natDegree = 1890 ∧ ℚ⟮a⟯ = ℚ⟮Cstar⟯ ∧
      ∀ n : ℕ, 0 < n →
        f n a ≤ Cstar ∧ (f n a = Cstar ↔ n = 42 ∨ n = 43) ∧
        (n ≠ 42 → n ≠ 43 → f n a ≤ 31581133/10000000)) ∧
    IsAlgebraic ℚ Cstar ∧ (minpoly ℚ Cstar).natDegree = 1890 := by
  simp only [Cstar_eq, f_eq]
  obtain ⟨a,h⟩ := crossing_exists
  refine ⟨rfl,minimax,⟨a,h.pos,?_,h.algebraic.1,parameter_degree h,crossing_fields h,
    ?_⟩,algebraic_answer,answer_degree⟩
  · have hc : Pencil.c = 0.9644941894941220982833938745136211430401 := by
      norm_num [Pencil.c]
    rw [← hc]
    exact h.location
  · intro n hn
    obtain ⟨h₁,h₂⟩ := lengths_of_checks Regular.verified Tab.Data.verified h n hn
    exact ⟨h₁,h₂,inactive_level h.test
      (certificates_of_checks h.test Regular.verified Tab.Data.verified) hn⟩

/-- The algebraic characterization, including the isolating interval. -/
theorem isolation {x : ℝ} (hx : x ∈ Icc (31581133/10000000 : ℝ) (31581134/10000000)) :
    Polynomial.aeval x (Polynomial.resultant (Algebraic.P 42) (Algebraic.P 43) 43 44) = 0 ↔
      x = Cstar := by
  rw [Cstar_eq]
  exact isolated_answer hx

theorem digits :
    (31581133491378037656915644462779165875058433949469487034125973901204150571396395545645739239021536452:ℝ) / 10^100
      < Cstar ∧ Cstar <
    (31581133491378037656915644462779165875058433949469487034125973901204150571396395545645739239021536453:ℝ) / 10^100 := by
  rw [Cstar_eq]
  exact answer_hundred

open Filter Topology

/-- The estimate with the two different costs is valid throughout one
neighborhood of the minimizing parameter for all finite inputs. -/
theorem blocks :
    ∃ a : ℝ, 0 < a ∧ f 42 a = Cstar ∧ f 43 a = Cstar ∧
      ∀ᶠ t in 𝓝 a, ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x → ∀ u : Fin n → ℂ,
        ‖sumOff x u‖ ≤ f 42 t * part 42 hn x u + f 43 t * part 43 hn x u +
          (31581133 / 10000000) * (full hn x u - part 42 hn x u - part 43 hn x u) := by
  obtain ⟨a,h⟩ := crossing_exists
  simp only [Cstar_eq,f_eq]
  refine ⟨a,h.pos,h.left,h.right,?_⟩
  filter_upwards [h.near] with t ht
  exact fun _ hn _ hx u => blocks_of_checks Regular.verified Tab.Data.verified ht hn hx u

/-- For every extremizing sequence the weighted proportions tend to
the two values determined by the derivatives at the crossing. -/
theorem proportions :
    ∃ a ω : ℝ, 0 < a ∧ f 42 a = Cstar ∧ f 43 a = Cstar ∧
      ω = -deriv (f 43) a / (deriv (f 42) a - deriv (f 43) a) ∧
      5946437364/10^10 < ω ∧ ω < 5946437365/10^10 ∧
      ∀ (N : ℕ → ℕ) (hn : ∀ k, 2 ≤ N k)
        (x : (k : ℕ) → Fin (N k) → ℝ), (∀ k, StrictMono (x k)) →
        ∀ (u : (k : ℕ) → Fin (N k) → ℂ), (∀ k, u k ≠ 0) →
        Tendsto (fun k => ‖sumOff (x k) (u k)‖ / full (hn k) (x k) (u k)) atTop (𝓝 Cstar) →
        Tendsto (fun k => part 42 (hn k) (x k) (u k) / full (hn k) (x k) (u k)) atTop (𝓝 ω) ∧
        Tendsto (fun k => part 43 (hn k) (x k) (u k) / full (hn k) (x k) (u k)) atTop (𝓝 (1-ω)) := by
  obtain ⟨a,h⟩ := crossing_exists
  have hs := Mixture.share_digits h.test
  simp only [Cstar_eq,f_eq]
  refine ⟨a,Mixture.share a,h.pos,h.left,h.right,?_,hs.1,hs.2,?_⟩
  · rw [(Mixture.derivative (Or.inl rfl) h).deriv,(Mixture.derivative (Or.inr rfl) h).deriv]
    rfl
  · exact proportions_of_checks Regular.verified Tab.Data.verified h

/-- The first clause uses just the evaluation of the ordinary table.
The second uses the lower bound, independent of either large evaluation. -/
theorem valley :
    (∀ (n : ℕ) (hn : 2 ≤ n+1) (x : Fin (n+1) → ℝ), StrictMono x →
      NoPeak (gaps x) → ∀ u : Fin (n+1) → ℂ,
      ‖sumOff x u‖ ≤ (31581133 / 10000000) * full hn x u) ∧
    (∃ n₀, ∀ n ≥ n₀, ∃ (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x ∧ ∃ u : Fin n → ℂ,
      (31581133 / 10000000) * full hn x u < ‖sumOff x u‖) := by
  exact ⟨fun _ hn _ hx hg u => valley_of_check Tab.Data.verified hn hx hg u, eventually_better⟩

/-- The optimal constant with the weighted proportion at length 42
prescribed exactly. The lower examples meet both constraints. -/
theorem fixed :
    ∃ a ω : ℝ, 0 < a ∧ f 42 a = Cstar ∧ f 43 a = Cstar ∧
      ω = -deriv (f 43) a / (deriv (f 42) a - deriv (f 43) a) ∧
      ∀ᶠ p in 𝓝 ω, p ∈ Ioo (0:ℝ) 1 ∧ ∃ t : ℝ, 0 < t ∧
        let G := fun s => p * f 42 s + (1-p) * f 43 s
        (∀ s, 0 < s → s ≠ t → G t < G s) ∧
        (∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x → ∀ u : Fin n → ℂ,
          u ≠ 0 → part 42 hn x u = p * full hn x u →
            ‖sumOff x u‖ < G t * full hn x u) ∧
        (∀ c, c < G t → ∃ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x ∧
          ∃ u : Fin n → ℂ, u ≠ 0 ∧ part 42 hn x u = p * full hn x u ∧
            part 43 hn x u = (1-p) * full hn x u ∧ c * full hn x u < ‖sumOff x u‖) := by
  obtain ⟨a,h⟩ := crossing_exists
  simp only [Cstar_eq,f_eq]
  refine ⟨a,Mixture.share a,h.pos,h.left,h.right,?_,?_⟩
  · rw [(Mixture.derivative (Or.inl rfl) h).deriv,(Mixture.derivative (Or.inr rfl) h).deriv]
    rfl
  · filter_upwards [Mixture.balanced_near h] with p hp
    obtain ⟨t,ht⟩ := hp
    refine ⟨ht.inside,t,ht.point.pos,fun _ => ht.unique,?_,?_⟩
    · intro n hn x hx u hu he
      rw [sumOff,off_diagonal]
      exact ht.strict Regular.verified Tab.Data.verified hn hx hu he
    · intro c hc
      obtain ⟨n,hn,x,hx,u,hu,h₁,h₂,hi⟩ := ht.example hc
      refine ⟨n,hn,x,hx,u,hu,h₁,h₂,?_⟩
      rwa [sumOff,off_diagonal]

def fixedConstant (p : ℝ) := sInf (Mixture.boundAt p)

/-- The exact leading cost at the optimal proportion. The same power
of the distance to this proportion gives a uniform bound for every
finite input, including those with weight on unmarked sites. -/
theorem quadratic :
    ∃ a ω : ℝ, 0 < a ∧ f 42 a = Cstar ∧ f 43 a = Cstar ∧
      ω = -deriv (f 43) a / (deriv (f 42) a - deriv (f 43) a) ∧
      (let D := deriv (f 42) a - deriv (f 43) a
       let B := deriv (deriv (fun t => ω*f 42 t+(1-ω)*f 43 t)) a
       0 < D ∧ 0 < B ∧ Tendsto (fun p => (Cstar-fixedConstant p)/(p-ω)^2)
         (𝓝[≠] ω) (𝓝 (D^2/(2*B)))) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x →
        ∀ u : Fin n → ℂ, u ≠ 0 →
        ‖sumOff x u‖ / full hn x u +
          (Cstar-31581133/10000000)/2 *
            ((full hn x u - part 42 hn x u - part 43 hn x u) / full hn x u) +
          c * (part 42 hn x u / full hn x u - ω)^2 ≤ Cstar := by
  obtain ⟨a,h⟩ := crossing_exists
  simp only [Cstar_eq,f_eq,sumOff,off_diagonal]
  refine ⟨a,Mixture.share a,h.pos,h.left,h.right,?_,
    Mixture.law h Regular.verified Tab.Data.verified,
    Mixture.quadratic_of_checks h Regular.verified Tab.Data.verified⟩
  rw [(Mixture.derivative (Or.inl rfl) h).deriv,(Mixture.derivative (Or.inr rfl) h).deriv]
  rfl

/-- For consecutive pairs with comparable spacings there is an explicit
loss if either spacing is smaller than the original gap. -/
theorem penalty (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : StrictMono x)
    (u : Fin n → ℂ) (hu : u ≠ 0) :
    2 * Real.pi * ‖sumOff x u‖ + 1/1000000 * Gap.total x (b hn x) u <
      2 * Real.pi * (Cstar * full hn x u - (Cstar - 31581133/10000000)/2 *
        (full hn x u - part 42 hn x u - part 43 hn x u)) := by
  have hb := nearest_spacing hn hx.injective
  have h₀ : full hn x u - part 42 hn x u - part 43 hn x u = outside (spacing hn x) u := by
    rw [full_eq,part_eq,part_eq,split_weight hb.pos]; ring
  rw [h₀,Cstar_eq,sumOff,off_diagonal,norm_hilbertSum,full_eq]
  exact Gap.estimate Regular.verified Tab.Data.verified (by omega) hx hb hu

/-- The deviation of the square roots of the weights on every marked
block, together with the distortion of its gaps. The weights are
normalized to the mass of that block. See Profile.Block.contribution. -/
theorem stability :
    ∃ a : ℝ, 0 < a ∧ f 42 a = Cstar ∧ f 43 a = Cstar ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x → ∀ u : Fin n → ℂ,
        0 ≤ Profile.distance x (b hn x) u a ∧
        Profile.distance x (b hn x) u a ≤
          10^18 * (Cstar * full hn x u - ‖sumOff x u‖) := by
  obtain ⟨a,h⟩ := crossing_exists
  rw [f_eq,f_eq,Cstar_eq]
  refine ⟨a,h.pos,h.left,h.right,?_⟩
  intro n hn x hx u
  have hb := nearest_spacing hn hx.injective
  rw [sumOff,off_diagonal,norm_hilbertSum,full_eq]
  exact ⟨Profile.distance_nonneg hx hb.toAdmissible u a,
    Profile.stability Regular.verified Tab.Data.verified h (by omega) hx hb u⟩

/-- The stronger inequality for arbitrary auxiliary radii has an
exact local answer on both sides of its minimizing parameter. -/
theorem branches :
    ∃ a : ℝ, 0 < a ∧ f 42 a = Cstar ∧ f 43 a = Cstar ∧
      ∀ᶠ t in 𝓝 a, 0 < t ∧ ∀ c : ℝ,
        Strong t c ↔ (if t ≤ a then f 43 t else f 42 t) ≤ c := by
  obtain ⟨a,h⟩ := crossing_exists
  simp only [Cstar_eq,f_eq]
  exact ⟨a,h.pos,h.left,h.right,Extension.branches_of_checks Regular.verified Tab.Data.verified h⟩

/-- The best ratio on exactly n points. Every zero coefficient
still counts when computing the spacings. -/
def CN (n : ℕ) (hn : 2 ≤ n) : ℝ :=
  sSup {r | ∃ (x : Fin n → ℝ) (u : Fin n → ℂ), StrictMono x ∧ u ≠ 0 ∧
    ‖sumOff x u‖ / (∑ j, ‖u j‖^2 / b hn x j) = r}

theorem CN_eq (n : ℕ) (hn : 2 ≤ n) : CN n hn = Rate.finiteConstant n := by
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨x,u,hx,hu,rfl⟩
    refine ⟨x,spacing hn x,u,hx,nearest_spacing hn hx.injective,hu,?_⟩
    have hh : sumOff x u = hilbertSum x u := off_diagonal x u
    simp only [hh,W,weight,mass,Complex.normSq_eq_norm_sq]
    rfl
  · rintro ⟨x,d,u,hx,hd,hu,rfl⟩
    refine ⟨x,u,hx,hu,?_⟩
    have he : b hn x = d := hd.spacing_eq hn
    rw [he,show sumOff x u = hilbertSum x u from off_diagonal x u]
    simp only [W,weight,mass,Complex.normSq_eq_norm_sq]

theorem CN_mono {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : m ≤ n) :
    CN m hm ≤ CN n hn := by
  rw [CN_eq,CN_eq]
  exact Rate.finite_mono hm h

/-- For each fixed size there is a maximum, and each new size
gives a strictly larger constant. These statements require no
long computations. -/
theorem finite_maximum (n : ℕ) (hn : 2 ≤ n) :
    CN n hn < CN (n+1) (by omega) ∧
    (∃ (x : Fin n → ℝ) (u : Fin n → ℂ), StrictMono x ∧ ClosedGaps n x (b hn x) ∧
      (∀ j, u j ≠ 0) ∧ ‖sumOff x u‖ / (∑ j, ‖u j‖^2 / b hn x j) = CN n hn) ∧
    ∀ (x : Fin n → ℝ), StrictMono x → ∀ u : Fin n → ℂ, u ≠ 0 →
      ‖sumOff x u‖ / (∑ j, ‖u j‖^2 / b hn x j) = CN n hn → ∀ j, u j ≠ 0 := by
  rw [CN_eq,CN_eq]
  refine ⟨FixedSize.strict (by omega),?_,?_⟩
  · obtain ⟨x,d,u,hx,hd,hg,hu,he⟩ := FixedSize.closed_max hn
    have h : b hn x = d := hd.spacing_eq hn
    refine ⟨x,u,hx,h.symm ▸ hg,hu,?_⟩
    rw [h,show sumOff x u = hilbertSum x u from off_diagonal x u]
    simpa only [W,weight,mass,Complex.normSq_eq_norm_sq] using he
  intro x hx u hu he
  apply FixedSize.every_nonzero hn (nearest_spacing hn hx.injective).toAdmissible hu
  rw [show sumOff x u = hilbertSum x u from off_diagonal x u] at he
  simpa only [W,weight,mass,Complex.normSq_eq_norm_sq] using he

/-- Theorem 11.1. The size N is the number of points, with the two
absolute constants independent of the configuration and of N. -/
theorem rate :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (hN : 2 ≤ N),
      c / Real.log N ^ 4 ≤ Cstar - CN N hN ∧
      Cstar - CN N hN ≤ C / Real.log N ^ 4 := by
  simp only [CN_eq,Cstar_eq]
  exact finite_rate

/-- Appendix E. The same sharp coefficient for both inequalities.
Here r counts frequencies. The number N of consecutive Fourier
coefficients in Primal is arbitrary. -/
def AR (r : ℕ) (τ : ℝ) := Sieve.Fixed.best r τ

theorem finite_sieve (r : ℕ) (hr : 2 ≤ r) (τ : ℝ) (ht : τ ∈ Icc (0:ℝ) 1) :
    IsLeast {A : ℝ | 0 < A ∧ Sieve.Fixed.Primal r A τ} (AR r τ) ∧
    IsLeast {A : ℝ | 0 < A ∧ Sieve.Fixed.Periodic r A τ} (AR r τ) ∧
    CN r hr / Real.pi ≤ AR r τ ∧ ∀ (m : ℕ) (hm : 0 < m),
        AR r τ ≤ (1/Real.pi + 1/m + 1/Real.sqrt m) *
          CN (m*r) (hr.trans (Nat.le_mul_of_pos_left _ hm)) + 1/m := by
  simp only [CN_eq, AR]
  exact ⟨Sieve.Fixed.best_primal hr ht, Sieve.Fixed.best_periodic hr ht,
    Sieve.Fixed.best_bounds hr ht⟩

/-- The constants are uniform over the entire interval of savings. -/
theorem sieve_rate :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, 2 ≤ r → ∀ τ : ℝ, τ ∈ Icc (0:ℝ) 1 →
      c / Real.log r ^ 4 ≤ Cstar/Real.pi - AR r τ ∧
      Cstar/Real.pi - AR r τ ≤ C / Real.log r ^ 4 := by
  rw [Cstar_eq]
  exact Sieve.Fixed.rate_of_checks Regular.verified Tab.Data.verified

end WeightedHilbert.Paper


