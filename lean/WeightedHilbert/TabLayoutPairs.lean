import WeightedHilbert.TabLayoutPrices

/-!
# Recovering a pair from the four lists of checked comparisons
-/
noncomputable section
namespace WeightedHilbert.Tab.Layout
open Strings

variable {d : Layout} {mesh : List ℕ} {K L : ℕ → List ℕ}
  {J : D4Values} {i j : ℕ} {w : Search} {sf sb marked : Bool} {f b : Prop}

theorem hit_mem {v : Lookup} {u : Jobs} (h : hit v u i j = true) : (i,j) ∈ u := by
  simp only [hit,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨k,_,hk,he⟩ := h
  rw [getElem!_pos u k hk] at he
  exact Array.mem_iff_getElem.mpr ⟨k,hk,he⟩

private theorem Checked.pair_case (h : d.Checked mesh K L J)
    (hi : i < d.rows.size) (hj : j < d.rows.size)
    (hf : sf = true → f) (hb : sb = true → b) (hc : d.compare J w i j marked sf sb = true) :
    Pair (knots d.X) (if marked then η else 1) f b
      (d.row mesh K L i) (d.row mesh K L j) (d.row mesh K L d.rev[j]!) := by
  have hr : ((23/32 : ℚ) : ℝ) = ρ := by norm_num [ρ]
  have he : ((15/16 : ℚ) : ℝ) = η := by norm_num [η]
  have ha := h.data.reserve (mesh := mesh) (K := K) (L := L) hi
  cases marked with
  | false =>
    simp only [compare,Bool.false_eq_true,if_false,Bool.and_eq_true,Bool.or_eq_true] at hc
    obtain ⟨hl,⟨hu,hfwd⟩,hrev⟩ := hc
    have fr := (h.points.front1 i j (hit_mem hfwd) hi hj).front
    rw [Rat.cast_one] at fr
    refine ⟨fr,fun hn => h.fee_rho hj (hl.resolve_left (mt hf hn)),h.fee_one hj hu,?_⟩
    intro hn
    have hbk := hit_mem (hrev.resolve_left (mt hb hn))
    have bk := (h.points.back1 i j hbk hi hj).back (by simp)
    rw [hr,Rat.cast_one,ha] at bk
    exact bk
  | true =>
    simp only [compare,if_true,Bool.and_eq_true,Bool.or_eq_true] at hc
    obtain ⟨hl,⟨hu,hfwd⟩,hrev⟩ := hc
    have fr := (h.points.frontη i j (hit_mem hfwd) hi hj).front
    rw [he] at fr
    refine ⟨fr,fun hn => h.fee_rho hj (hl.resolve_left (mt hf hn)),h.fee_eta hj hu,?_⟩
    intro hn
    have hbk := hit_mem (hrev.resolve_left (mt hb hn))
    have bk := (h.points.backη i j hbk hi hj).back (by simp)
    rw [hr,he,ha] at bk
    exact bk

theorem Checked.pair {g k : ℕ} (h : d.Checked mesh K L J)
    (hi : i < d.rows.size) (hj : j < d.rows.size)
    (hf : sf = true → f) (hb : sb = true → b)
    (hc : d.compare J w i j (decide (g = k)) sf sb = true) :
    Pair (knots d.X) (limit g k) f b
      (d.row mesh K L i) (d.row mesh K L j) (d.row mesh K L d.rev[j]!) := by
  simpa only [limit,decide_eq_true_eq] using h.pair_case hi hj hf hb hc

end WeightedHilbert.Tab.Layout
