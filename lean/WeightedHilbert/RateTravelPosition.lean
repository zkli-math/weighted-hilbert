import WeightedHilbert.Interior

/-!
# A cut cannot separate the sites of a marked string

On each recursive sublist we record what happens at its two external
gaps. A cut cannot lie on an internal gap of a marked string. Conversely,
an uncut sublist cannot extend beyond either end of a marked string.
-/
noncomputable section
namespace WeightedHilbert.RateTravel
open Strings

variable {n m : ℕ} {a d : Label} {b : Fin n → ℝ} {e : Fin m → Fin n}
  {p q : Fin m → ℝ} {x y : ℝ}

/-- The first spacing is external and the second one belongs to this sublist. -/
def Border (x y : ℝ) (a : Label) :=
  min x y ≤ η * max x y ∧ (x < σ*y → a = 0)

private theorem small_ratio (hy : 0 < y) (h : x < σ*y) : x / max x y < σ := by
  have hxy := h.trans (mul_lt_of_lt_one_left hy sigma_lt_one)
  rw [max_eq_right hxy.le]
  exact (div_lt_iff₀ hy).mpr h

lemma border_of_cut (hy : 0 < y) (h : Across d a (x/max x y) (y/max x y)) : Border x y a := by
  have hm : 0 < max x y := lt_max_of_lt_right hy
  have hη := sigma_lt_rho.trans rho_lt_eta
  constructor
  · rcases h with ⟨_,_,_,hs⟩|⟨_,_,_,hs⟩|⟨_,_,_,hs⟩|⟨_,_,_,hs⟩
    · exact (min_le_right _ _).trans ((div_le_iff₀ hm).mp (hs.2.trans hη.le))
    · exact (min_le_left _ _).trans ((div_le_iff₀ hm).mp (hs.2.trans hη.le))
    · exact (min_le_right _ _).trans ((div_le_iff₀ hm).mp (hs.2.trans rho_lt_eta.le))
    · exact (min_le_left _ _).trans ((div_le_iff₀ hm).mp (hs.2.trans rho_lt_eta.le))
  intro hs
  have ht := small_ratio hy hs
  rcases h with ⟨_,_,hp,_⟩|⟨_,ha,_,_⟩|⟨_,_,hp,_⟩|⟨_,_,_,hp⟩
  · exact (sigma_lt_one.not_ge (hp ▸ ht.le)).elim
  · exact ha
  · exact (sigma_lt_one.not_ge (hp ▸ ht.le)).elim
  · exact (ht.not_ge hp.1).elim

structure Position (b : Fin n → ℝ) (e : Fin m → Fin n) (a d : Label)
    (p q : Fin m → ℝ) : Prop extends Placement b e a d p q where
  first : ∀ z : Fin m, z.val = 0 → ∀ j : Fin n, j.val+1 = (e z).val → Border (b j) (b (e z)) a
  last : ∀ t : Fin m, t.val+1 = m → ∀ j : Fin n, (e t).val+1 = j.val → Border (b j) (b (e t)) d

theorem Position.full {x : Fin n → ℝ} (hc : ClosedGaps n x b) :
    Position b id 2 2 (forward x b) (backward x b) := by
  refine ⟨full_placement hc,?_,?_⟩ <;> intro z hz j hj <;> simp only [id_eq] at hj <;> omega

lemma Position.internal (hb : ∀ i, 0 < b i) (pl : Position b e a d p q)
    (hs : Above ρ p q) {i j : Fin m} (hij : i.val+1 = j.val) :
    ¬ ToLeft b (e j) ∧ ¬ ToRight b (e i) := by
  obtain ⟨he,hp,hq⟩ := pl.step i j hij
  obtain ⟨hi,hj⟩ := le_min_iff.mp (hs i j hij)
  constructor
  · rintro ⟨k,hk,h⟩
    have heq : k = e i := Fin.ext (by omega)
    subst k
    rw [hp] at hi
    exact ((small_ratio (hb _) h).trans sigma_lt_rho).not_ge hi
  · rintro ⟨k,hk,h⟩
    have heq : k = e j := Fin.ext (by omega)
    subst k
    rw [hq,max_comm] at hj
    exact ((small_ratio (hb _) h).trans sigma_lt_rho).not_ge hj

theorem Position.marked (hb : ∀ i, 0 < b i) (pl : Position b e a d p q)
    (hs : Above ρ p q) {s : Fin m} (ht : ActiveBlock b (e s)) :
    Candidate m a d ∧ Above η p q := by
  obtain ⟨k,_,l,r,hk,hk',hl,hr,hc,hL,hR,hins⟩ := ht
  have hm : 0 < m := Nat.zero_lt_of_lt s.isLt
  let z : Fin m := ⟨0,by omega⟩
  let t : Fin m := ⟨m-1,by omega⟩
  have hz : z.val = 0 := rfl
  have hlast : t.val+1 = m := by dsimp [t]; omega
  have off := pl.toPlacement.offset z hz
  have h₁ := off s
  have h₂ := off t
  have hleft : e z = l := by
    apply le_antisymm
    · by_contra! he
      let k : Fin n := ⟨(e z).val-1,by omega⟩
      have hkz : k.val+1 = (e z).val := by dsimp [k]; omega
      exact (hins k (e z) (by omega) hkz (by omega)).not_ge (pl.first z hz k hkz).1
    · by_contra! he
      let j : Fin m := ⟨l.val-(e z).val,by omega⟩
      have hj : e j = l := Fin.ext (by rw [off]; dsimp [j]; omega)
      let i : Fin m := ⟨j.val-1,by omega⟩
      have hij : i.val+1 = j.val := by dsimp [i,j]; omega
      exact (pl.internal hb hs hij).1 (hj.symm ▸ hL)
  have hright : e t = r := by
    apply le_antisymm
    · by_contra! he
      let i : Fin m := ⟨r.val-(e z).val,by omega⟩
      have hi : e i = r := Fin.ext (by rw [off]; dsimp [i]; omega)
      let j : Fin m := ⟨i.val+1,by dsimp [i]; omega⟩
      have hij : i.val+1 = j.val := rfl
      exact (pl.internal hb hs hij).2 (hi.symm ▸ hR)
    · by_contra! he
      let k : Fin n := ⟨(e t).val+1,by omega⟩
      have htk : (e t).val+1 = k.val := rfl
      have bad := (pl.last t hlast k htk).1
      rw [min_comm,max_comm] at bad
      exact (hins (e t) k (by omega) htk (by omega)).not_ge bad
  constructor
  · refine ⟨?_,?_,by omega,by omega⟩
    · obtain ⟨j,hj,h⟩ := hL
      rw [← hleft] at hj h
      exact (pl.first z hz j hj).2 h
    · obtain ⟨j,hj,h⟩ := hR
      rw [← hright] at hj h
      exact (pl.last t hlast j hj).2 h
  intro i j hij
  obtain ⟨he,hp,hq⟩ := pl.step i j hij
  have hi := off i
  have hj := off j
  have h := (hins (e i) (e j) (by omega) he (by omega)).le
  have hpos : 0 < max (b (e i)) (b (e j)) := lt_max_of_lt_left (hb _)
  rw [hp,hq,le_min_iff,le_div_iff₀ hpos,le_div_iff₀ hpos]
  exact le_min_iff.mp h

/-- At a cut the original exterior conditions remain valid. The two
new boundary conditions are consequences of the ratios at that cut. -/
lemma Position.split {k : ℕ} {p q : Fin (k+m) → ℝ} {e : Fin (k+m) → Fin n}
    {s t : Label} (hb : ∀ i, 0 < b i) (hk : 0 < k) (hm : 0 < m)
    (pl : Position b e a d p q) (cut : JoinAt k s t p q)
    (strict : ∀ i j : Fin (k+m), i.val+1 = k → j.val = k →
      (s = 0 → q j < σ) ∧ (t = 0 → p i < σ)) :
    Position b (e ∘ Fin.castAdd m) a s (p ∘ Fin.castAdd m) (q ∘ Fin.castAdd m) ∧
    Position b (e ∘ Fin.natAdd k) t d (p ∘ Fin.natAdd k) (q ∘ Fin.natAdd k) := by
  let i : Fin (k+m) := ⟨k-1,by omega⟩
  let j : Fin (k+m) := ⟨k,by omega⟩
  have hi : i.val+1 = k := by dsimp [i]; omega
  have hj : j.val = k := rfl
  have side (x y : Fin (k+m)) (hx : x.val+1 = k) (hy : y.val = k) :
      Border (b (e y)) (b (e x)) s ∧ Border (b (e x)) (b (e y)) t := by
    obtain ⟨_,hp,hq⟩ := pl.step x y (hx.trans hy.symm)
    have h := cut x y hx hy
    rw [hp,hq] at h
    exact ⟨border_of_cut (d := t) (hb _) (by rw [max_comm]; exact h.symm),
      border_of_cut (hb _) h⟩
  constructor
  · refine ⟨⟨fun x y hxy => pl.step _ _ hxy,fun ha x hx => pl.lower ha _ hx,?_⟩,
      fun x hx => pl.first _ hx,?_⟩
    · intro hs x hx
      exact pl.toPlacement.toRight hb (i := Fin.castAdd m x) (j := j) hx
        ((strict (Fin.castAdd m x) j hx hj).1 hs)
    · intro x hx y hy
      change (e (Fin.castAdd m x)).val+1 = y.val at hy
      have he := (pl.step (Fin.castAdd m x) j hx).1
      have eq : y = e j := Fin.ext (by omega)
      subst y
      exact (side (Fin.castAdd m x) j hx hj).1
  · refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro x y hxy
      exact pl.step (Fin.natAdd k x) (Fin.natAdd k y) (by
        rw [Fin.coe_natAdd,Fin.coe_natAdd]; omega)
    · intro ht x hx
      have hx' : (Fin.natAdd k x).val = k := by rw [Fin.coe_natAdd,hx,add_zero]
      exact pl.toPlacement.toLeft hb (i := i) (j := Fin.natAdd k x) (hi.trans hx'.symm)
        ((strict _ _ hi hx').2 ht)
    · intro hd x hx
      exact pl.upper hd (Fin.natAdd k x) (by rw [Fin.coe_natAdd]; omega)
    · intro x hx y hy
      change y.val+1 = (e (Fin.natAdd k x)).val at hy
      have hx' : (Fin.natAdd k x).val = k := by rw [Fin.coe_natAdd,hx,add_zero]
      have he := (pl.step i (Fin.natAdd k x) (hi.trans hx'.symm)).1
      have eq : y = e i := Fin.ext (by omega)
      subst y
      exact (side i (Fin.natAdd k x) hi hx').2
    · intro x hx
      exact pl.last (Fin.natAdd k x) (by rw [Fin.coe_natAdd]; omega)

end WeightedHilbert.RateTravel
