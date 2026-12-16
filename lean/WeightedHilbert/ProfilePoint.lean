import WeightedHilbert.ProfileEnergy
import WeightedHilbert.ProfileCompare

/-!
# The pointwise estimate on a short subinterval of a gap
-/
noncomputable section
open MeasureTheory Set Filter
namespace WeightedHilbert.Profile
open Strings Stopping Regular Gap

variable {n h : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {i j : Fin n}
  {I J : Fin h} {a D t z : ℝ} {m : Fin h → ℝ}

def sizeOf (b : Fin n → ℝ) (u : Fin n → ℂ) (i : Fin n) := mass u i / b i

lemma size_nonneg (hb : ∀ i, 0 < b i) (u : Fin n → ℂ) (i : Fin n) :
    0 ≤ sizeOf b u i := div_nonneg (mass_nonneg u i) (hb i).le

def errorAt (w v M N : ℝ) := (√(w/M)-√(v/N))^2

lemma location {G P Q δ : ℝ} (hx : StrictMono x) (hb : Admissible x b)
    (hij : i.val+1 = j.val) (hG : G = x j-x i)
    (hp : P = b i/G) (hq : Q = b j/G)
    (hz : t = (z-x i)/G) (h : Tilt P Q t δ) :
    FirstTwo (fun k => |z-x k|) i j ∧ (z-x i)/b i = t/P ∧ (x j-z)/b j = (1-t)/Q ∧
    x i < z ∧ z < x j := by
  have hg : 0 < G := hG.symm ▸ sub_pos.mpr (hx (show i < j by omega))
  have hu : z-x i = t*G := ((eq_div_iff hg.ne').mp hz).symm
  have hv : x j-z = (1-t)*G := by linarith only [hu,hG]
  have hl : G/4 ≤ z-x i := by
    rw [hu]; nlinarith only [mul_le_mul_of_nonneg_right h.test.1 hg.le,hg]
  have hr : z-x i ≤ G/3 := by
    rw [hu]; nlinarith only [mul_le_mul_of_nonneg_right h.test.2 hg.le,hg]
  have hi : P*G = b i := (eq_div_iff hg.ne').mp hp
  have hj : Q*G = b j := (eq_div_iff hg.ne').mp hq
  refine ⟨first_two hx hb hij ?_ (hG ▸ hl) (hG ▸ hr),?_,?_,
    by linarith only [hg,hl],by linarith only [hg,hG,hr]⟩
  · rw [← hG,← hi]
    exact mul_le_mul_of_nonneg_right h.forward.1 hg.le
  · rw [hu,← hi,mul_div_mul_right _ _ hg.ne']
  · rw [hv,← hj,mul_div_mul_right _ _ hg.ne']

lemma two_costs (p : Plan x b u a) (hi : i.val+1 = j.val)
    (h₁ : p.r i = ray m D I) (h₂ : p.l j = ray m D J.rev)
    (hz : t = (z-p.y i)/(p.y j-p.y i))
    (h₃ : Tilt (forward p.y b i) (backward p.y b j) t (right x b i)) :
    p.cost i z = F (K m I (t/forward p.y b i)) ∧
    p.cost j z = F (K m J.rev ((1-t)/backward p.y b j)) + K m I (t/forward p.y b i) := by
  obtain ⟨hf,hg,hh,hl,hr⟩ := location p.mono p.spaced.toAdmissible hi rfl
    (forward_eq hi) (backward_eq hi) hz h₃
  let e := fun i => exponent (p.r i) (p.l i) (forward p.y b i)
    (backward p.y b i) (p.y i) (b i) z
  have f₁ : e i = K m I (t/forward p.y b i) := by
    dsimp [e]
    rw [exponent,if_pos hl,h₁,hg,no_band _ _ _ _ h₃.uncorrected.1]
  have f₂ : e j = K m J.rev ((1-t)/backward p.y b j) := by
    dsimp [e]
    rw [exponent,if_neg hr.not_gt,if_pos hr,h₂,hh,no_band _ _ _ _ h₃.uncorrected.2]
  exact ⟨(hf.first e).trans (congrArg F f₁),
    (hf.second e).trans (congrArg₂ (·+·) (congrArg F f₂) f₁)⟩

lemma density_eq {P G X c : ℝ} (hG : 0 < G) (hb : 0 < X)
    (hp : P = X/G) (ht : t = z/G) :
    G * (c/z^2) = P * (c/X) / t^2 := by
  rw [hp,ht]
  rcases eq_or_ne z 0 with rfl|hn
  · simp
  · field_simp

theorem pointwise (p : Plan x b u a) (hi : i.val+1 = j.val)
    (hn : h ≤ 55) (hm : MassRange m) (hr : ∀ i, m i.rev = m i) (hIJ : I.val+1 = J.val)
    (h₁ : p.r i = ray m D I) (h₂ : p.l j = ray m D J.rev)
    (hz : t = (z-p.y i)/(p.y j-p.y i))
    (h₃ : Tilt (forward p.y b i) (backward p.y b j) t (right x b i))
    (hc : (√(pole p.y (mass u) i z) * √(Real.exp (-p.cost j z)) -
      √(pole p.y (mass u) j z) * √(Real.exp (-p.cost i z)))^2 ≤ 2*p.err z) :
    errorAt (sizeOf b u i) (sizeOf b u j) (m I) (m J) ≤
      800*((p.y j-p.y i)*p.err z)+60000*right x b i*sizeOf b u i := by
  obtain ⟨cu,cv⟩ := two_costs p hi h₁ h₂ hz h₃
  have hg := sub_pos.mpr (p.mono (show i < j by omega))
  refine compare hn hm hr hIJ h₃ (by rw [cu]) (by rw [cv])
    (size_nonneg p.spaced.pos u i) (size_nonneg p.spaced.pos u j) hg
    (div_nonneg (mass_nonneg u i) (sq_nonneg _)) (div_nonneg (mass_nonneg u j) (sq_nonneg _))
    ?_ ?_ hc
  · exact density_eq hg (p.spaced.pos i) (forward_eq hi) hz
  · change (p.y j-p.y i) * (mass u j/(z-p.y j)^2) = _
    rw [sub_sq_comm z]
    apply density_eq hg (p.spaced.pos j) (backward_eq hi)
    rw [hz,eq_div_iff hg.ne']
    field_simp
    ring

end WeightedHilbert.Profile
