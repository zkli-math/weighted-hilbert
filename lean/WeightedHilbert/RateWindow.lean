import WeightedHilbert.RatePlan
import WeightedHilbert.RegularEntranceTail

/-!
# Passing through a neighborhood of at most 85 sites

At any marked site charged at the higher rate, one of its two
neighbors witnesses the origin of *both* rays in a model of length
between 33 and 55. This bounds both exponents away from the site.
-/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace WeightedHilbert.Rate
open Strings Stopping Regular Gap
variable {n m : ℕ} {x b : Fin n → ℝ} {u : Fin n → ℂ} {a μ : ℝ} {f : Tab.Data.Files}

def apart (i j : Fin n) : Prop := j.val + 43 ≤ i.val ∨ i.val + 43 ≤ j.val

lemma apart_comm (i j : Fin n) : apart i j ↔ apart j i := or_comm

lemma apart_ne {i j : Fin n} (h : apart i j) : i ≠ j := by unfold apart at h; omega

lemma window_card (i : Fin n) (s : Finset (Fin n)) (h : ∀ j ∈ s, ¬apart i j) :
    s.card ≤ 85 := by
  rw [← card_range 85]
  apply card_le_card_of_injOn (fun j => j.val+42-i.val)
  · intro j hj
    rw [mem_coe,mem_range]
    dsimp
    have := h j hj
    unfold apart at this
    omega
  · intro j hj k hk he
    have ha := h j hj
    have hb := h k hk
    unfold apart at ha hb
    dsimp at he
    omega

def bounded (s : Ray) := ∀ v : ℝ, 3/10 ≤ v → s.K v ≤ 100

lemma model_bounded {v : Fin m → ℂ} (ha : TestPoint a)
    (hd : Candidate m 0 0) (hr : ModelRows (Boundary.actual a) a v) (i : Fin m) :
    bounded (ray (mass v) (2*Real.pi*a) i) := by
  have hm (j : Fin m) := Approx.range hd.2.2.1 hd.2.2.2 j
    (Q_masses hd.2.2.1 hd.2.2.2 ha hr.solution j)
  intro t ht
  have ht' : 0 < t := by linarith
  refine (RegularEntrance.tailK (m := mass v) (fun j => by linarith [(hm j).1]) i ht').2.2.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [ht,(hm i).2,sq_nonneg (t-3/10)]

variable (p : Plan x b u a)

def interior (j : Fin n) := ActiveBlock b j ∧ ¬ Modest (p.r j) (p.l j)

lemma bounded_pair (ha : TestPoint a) (hx : StrictMono x) (hb : Admissible x b)
    {j : Fin n} (h : interior p j) : bounded (p.r j) ∧ bounded (p.l j) := by
  obtain ⟨⟨d,_,l,r,h₁,_,hl,hr,hc,_,_,hs⟩,hn⟩ := h
  obtain ⟨i,k,hi,hk,hik,hj⟩ : ∃ i k : Fin n,
      l ≤ i ∧ k ≤ r ∧ i.val + 1 = k.val ∧ (j = i ∨ j = k) := by
    by_cases he : j = r
    · exact ⟨⟨j.val-1,by omega⟩,j,by change l.val ≤ j.val-1; omega,hr,by change j.val-1+1=j.val; omega,Or.inr rfl⟩
    · exact ⟨j,⟨j.val+1,by omega⟩,hl,by change j.val+1 ≤ r.val; omega,rfl,Or.inl rfl⟩
  have hkeep : Keep (b i) (b k) (p.r i) (p.l i) (p.r k) (p.l k) := by
    refine ⟨hs _ _ hi hik hk,fun h => hn ?_⟩
    rcases hj with rfl|rfl
    · exact h.1
    · exact h.2
  obtain ⟨m,I,J,v,_,rows,⟨_,_,_,_,ca,_,_⟩,hR,hL,hR',hL'⟩ :=
    (Profile.kept p hx hb hik hkeep).1
  rcases hj with rfl|rfl
  · rw [hR,hL]; exact ⟨model_bounded ha ca rows I,model_bounded ha ca rows I.rev⟩
  · rw [hR',hL']; exact ⟨model_bounded ha ca rows J,model_bounded ha ca rows J.rev⟩

lemma exponent_bound {r l : Ray} {t q y c z : ℝ}
    (hr : Good r t) (hl : Good l q) (h : bounded r ∧ bounded l)
    (hc : 0 < c) (hz : 3/10*c ≤ |z-y|) : exponent r l t q y c z ≤ 100 := by
  unfold exponent
  split_ifs with h₁ h₂
  · rw [abs_of_pos (sub_pos.mpr h₁)] at hz
    exact (hr.k_le (div_pos (sub_pos.mpr h₁) hc)).trans (h.1 _ ((le_div_iff₀ hc).mpr hz))
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h₂)] at hz
    exact (hl.k_le (div_pos (sub_pos.mpr h₂) hc)).trans (h.2 _ ((le_div_iff₀ hc).mpr hz))
  · norm_num

def window (i : Fin n) : Finset (Fin n) := univ.filter fun j => interior p j ∧ ¬apart i j

theorem window_estimate (ha : TestPoint a) (hx : StrictMono x) (hb : Admissible x b)
    (i : Fin n) : ∀ᵐ z : ℝ, (∀ j, 3/10*b j ≤ |z-p.y j|) →
    ∑ j, pole p.y (mass u) j z ≤ factorLoss * (p.err z +
      ∑ j ∈ (window p i)ᶜ, pole p.y (mass u) j z) := by
  filter_upwards [p.subprob,ae_distinct p.mono.injective] with z hz h₁
  intro h
  rw [p.point]
  refine receive _ _ _ (fun j => div_nonneg (mass_nonneg _ _) (sq_nonneg _)) hz ?_
  have h₂ : (window p i).card ≤ 85 := window_card i _ (fun j hj => (mem_filter.mp hj).2.2)
  exact passing (window p i) _ (fun j => exponent (newR x b p.r p.l j) (newL x b p.r p.l j)
      (forward p.y b j) (backward p.y b j) (p.y j) (b j) z) h₁.1
    (fun j => exponent_pos (p.use.goodR j) (p.use.goodL j) (p.spaced.pos j) (h₁.2 j))
    (fun j hj => exponent_bound (p.use.goodR j) (p.use.goodL j)
      (bounded_pair p ha hx hb (mem_filter.mp hj).2.1) (hb.pos j) (h j)) h₂

end WeightedHilbert.Rate
