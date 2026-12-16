import WeightedHilbert.MarkedOrder

/-!
# Repeating a balanced pair

The insertion theorem can now be used with one fixed template. The
relative weights of the two lengths are unchanged in every copy,
hence after every round, and are still exact after maximizing the phases.
-/
noncomputable section
open Set Filter MeasureTheory
namespace WeightedHilbert.Insertion

variable {I J : Type} [Fintype I] [Fintype J] {p c s : ℝ}

def HasShare (p : ℝ) (X : Family I) : Prop :=
  ∃ w : ℝ, 0 < w ∧ Pieces X (p*w) ((1-p)*w)

theorem HasShare.next {Y : Family J} (hy : HasShare p Y)
    {X Z : State} (hx : HasShare p X.family) (h : Next Y X Z) : HasShare p Z.family := by
  obtain ⟨w,hw,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  obtain ⟨T,inst,q,R,d,pack,hR,_,_,rfl⟩ := h
  let f := fun i => (q i).scale * (q i).level * v
  have hq : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ =>
    (mul_pos (mul_pos (q i).scale_pos (q i).level_pos) hv).le
  refine ⟨w+∑ i, f i,add_pos_of_pos_of_nonneg hw hq,?_⟩
  have hh (a : ℝ) : a*(w+∑ i, f i) =
      a*w + ∑ i, (q i).scale * (q i).level * (a*v) := by
    rw [mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by unfold f; ring
  rw [hh p,hh (1-p)]
  exact hx.join (fun i => hy.relocate (q i)) (pack.disj_old Y hR)
    (fun _ _ hij => pack.disj_new Y hR hij)

theorem HasShare.reach {Y : Family J} (hy : HasShare p Y)
    {X Z : State} (hx : HasShare p X.family) (h : Reach Y X Z) : HasShare p Z.family := by
  induction h with
  | refl => exact hx
  | tail _ h ih => exact hy.next ih h

/-- The two equations on weights are exact. Only the target value c is relaxed. -/
def ProportionalExample (p c : ℝ) : Prop :=
  ∃ (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ), StrictMono x ∧ ∃ z : Fin n → ℂ, z ≠ 0 ∧
    part 42 hn x z = p * full hn x z ∧ part 43 hn x z = (1-p)*full hn x z ∧
    c * full hn x z < ‖hilbertSum x z‖

theorem HasShare.example {X : State} (h : HasShare p X.family) (hf : 0 < F X c 0) :
    ProportionalExample p c := by
  obtain ⟨v,hv,hp⟩ := h
  have hw : weight X.family.b X.family.m = v := by rw [hp.2.1];ring
  have hex : ∃ i, 0 < X.family.m i := by
    by_contra! hb
    have hz : X.family.m = 0 := funext fun i => le_antisymm (hb i) (X.family.nn i)
    simp [hz,weight] at hw
    exact hv.ne hw
  obtain ⟨i,hi⟩ := hex
  obtain ⟨j,hij,_⟩ := hp.1.attains i
  have hn : 2 ≤ Fintype.card X.I :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨i,j,hij⟩
  obtain ⟨w,hw',hm⟩ := phaseMaximum X.family.x X.family.m X.family.nn 0
  have he := (phaseIdentity X.family.x X.family.adm.injective w 0 le_rfl).2 hm
  simp only [phase, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] at he
  obtain ⟨e,hem⟩ := Compression.exists_increasing X.family.adm.injective
  obtain ⟨hfull,h₁,h₂⟩ := hp.read hw' e hem hn
  have hu : full hn (X.family.x ∘ e) (w ∘ e) = v := by rw [hfull]; ring
  refine ⟨_,hn,_,hem,w ∘ e,?_,?_,?_,?_⟩
  · intro hz
    rw [hz] at hu
    simp [full] at hu
    exact hv.ne hu
  · rw [hu,h₁]
  · rw [hu,h₂]
  · rw [F,zero_mul,add_zero,hw,← hw',he,sub_pos] at hf
    rw [hu,hilbertSum_comp,norm_hilbertSum]
    exact hf.trans_le (le_abs_self _)

theorem repeat_pair {Y : Family J} (hy : Pieces Y p (1-p)) (hs : 0 < s)
    (hstart : c < s * exterior Y.x Y.b Y.m)
    (h₁ : 0 < gain Y c s) (h₂ : 0 < gain Y c 0) : ProportionalExample p c := by
  let X : State := ⟨J,inferInstance,Y⟩
  have h : HasShare p Y := ⟨1,one_pos,by simpa using hy⟩
  have hf : 0 < F X c s := by
    have he : 0 ≤ energy Y.x Y.m 0 :=
      div_nonneg (integral_nonneg fun z => Y.entropy_nn (le_refl 0) z) (by positivity)
    change 0 < energy Y.x Y.m 0 + s * exterior Y.x Y.b Y.m - c * weight Y.b Y.m
    rw [hy.2.1,add_sub_cancel, mul_one]
    linarith
  obtain ⟨Z,hz,hf'⟩ := transfer Y (le_refl 0) hs h₁ h₂ hf
  exact (h.reach h hz).example hf'

end WeightedHilbert.Insertion
