import WeightedHilbert.FixedShare

/-!
# An allowance which remains valid after insertion

An amount can be assigned to a family when it pays for its sites in
every larger ordered list in which the given radii are respected.
The definition immediately gives additivity under packing. The fee
at a site may depend on the whole larger list.
-/
noncomputable section
open Set MeasureTheory Metric
namespace WeightedHilbert.Extension
open Insertion Strings

abbrev Fee := (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ

def localFee (t : ℝ) : Fee := fun _ _ b => siteLevel b t

structure Sound (t : ℝ) (L : Fee) : Prop where
  upper : ∀ {n : ℕ} {x b : Fin n → ℝ}, StrictMono x → Nearest x b →
    ∀ i, L n x b i ≤ siteLevel b t i
  bound : ∀ {n : ℕ} {x b : Fin n → ℝ}, 2 ≤ n → StrictMono x → Nearest x b →
    ∀ u : Fin n → ℂ, |H x u| ≤ ∑ i, L n x b i * (mass u i / b i)

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
  {X : Family I} {Y : Family J} {t C D : ℝ} {L : Fee}

structure Cap (L : Fee) (X : Family I) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  pay : ∀ {n : ℕ} {x b : Fin n → ℝ}, StrictMono x → Nearest x b →
    ∀ (e : I → Fin n) (z h : ℝ), 0 < h →
    (∀ i, x (e i) = z+h*X.x i) → (∀ i, h*X.b i ≤ b (e i)) →
      ∑ i, L n x b (e i) * (h*X.m i / b (e i)) ≤ C

theorem local_sound {m : ℕ} {data : Tab.Data.Files} (hr : Regular.verify m = true)
    (hd : Tab.Data.verify data = true) (ht : TestPoint t) : Sound t (localFee t) := by
  refine ⟨fun _ _ _ => le_rfl,?_⟩
  intro n x b hn hx hb u
  by_cases hu : u = 0
  · simp [hu,H,cForm,mass]
  exact (refined_bound (by omega) hx hb u hu ht (Boundary.M₂_nonneg ht)
    (fun _ => models_of_checks ht hr hd) (certificates_of_checks ht hr hd).table).le

lemma Sound.full (hl : Sound t L) (ht : TestPoint t) (X : Family I) :
    Cap L X (envelope t * weight X.b X.m) := by
  have he : 0 ≤ envelope t := (by norm_num [tabLevel] : 0 ≤ tabLevel).trans ht.le_envelope
  refine ⟨mul_nonneg he (Finset.sum_nonneg fun i _ => div_nonneg (X.nn i) (X.adm.pos i).le),?_⟩
  intro n x b hx hb e z h hh _ hr
  rw [weight,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hu : siteLevel b t (e i) ≤ envelope t := by
    unfold siteLevel
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact ht.le_envelope
  refine (mul_le_mul_of_nonneg_right ((hl.upper hx hb _).trans hu)
    (div_nonneg (mul_nonneg hh.le (X.nn i)) (hb.pos _).le)).trans ?_
  apply mul_le_mul_of_nonneg_left _ he
  apply (div_le_div_iff₀ (hb.pos _) (X.adm.pos i)).mpr
  linarith only [mul_le_mul_of_nonneg_left (hr i) (X.nn i)]

theorem Cap.relocate (hc : Cap L X C) (p : Cell) :
    Cap L (p.relocate X) (p.scale*p.level*C) := by
  have h := (mul_pos p.scale_pos p.level_pos).le
  refine ⟨mul_nonneg h hc.nonneg,?_⟩
  intro n x b hx hb e z d hd he hr
  have hm := hc.pay hx hb e (z+d*p.center) (d*p.scale) (mul_pos hd p.scale_pos)
    (fun i => by rw [he]; change z+d*p.push (X.x i) = _; unfold Cell.push; ring)
    (fun i => by rw [mul_assoc]; exact hr i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm h)
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  change L n x b (e i) * (d * (p.scale^2*p.level*X.m i) / b (e i)) = _
  ring

theorem Cap.pack (hc : Cap L X C) (hd : Cap L Y D) {R d : ℝ} {p : T → Cell}
    (pack : Packing X R d p) (hy : occupied Y.x Y.b ⊆ closedBall 0 R) :
    Cap L (pack.insertAll Y hy) (C+∑ i, (p i).scale*(p i).level*D) := by
  refine ⟨add_nonneg hc.nonneg (Finset.sum_nonneg fun i _ => (hd.relocate (p i)).nonneg),?_⟩
  intro n x b hx hb e z h hh he hr
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  refine add_le_add (hc.pay hx hb (fun i => e (.inl i)) z h hh
    (fun i => he (.inl i)) (fun i => hr (.inl i))) ?_
  exact Finset.sum_le_sum fun i _ => (hd.relocate (p i)).pay hx hb (fun j => e (.inr (i,j)))
    z h hh (fun j => he (.inr (i,j))) (fun j => hr (.inr (i,j)))

end WeightedHilbert.Extension
