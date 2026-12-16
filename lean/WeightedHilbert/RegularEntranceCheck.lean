import WeightedHilbert.RegularEntranceBox

/-!
# Soundness of the finite residual test

The same quartic formula is evaluated over real numbers and over
outward-rounded boxes. Testing the upper endpoints for all pieces
proves the bound on the entire closed interval.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.RegularEntrance
open Regular

variable {n : ℕ} {m : Fin n → ℝ} {L R : ℕ → ℕ → Box} {bm : Array Box}

structure Quartic.Contains (P : Quartic Box) (p : Quartic ℝ) : Prop where
  c0 : P.c0.Contains p.c0
  c1 : P.c1.Contains p.c1
  c2 : P.c2.Contains p.c2
  c3 : P.c3.Contains p.c3
  c4 : P.c4.Contains p.c4

lemma Quartic.Contains.eval {P : Quartic Box} {p : Quartic ℝ} (h : P.Contains p)
    {Y : Box} {y : ℝ} (hy : Y.Contains y) : (P.eval Y).Contains (p.eval y) :=
  h.c0.add (hy.mul (h.c1.add (hy.mul (h.c2.add (hy.mul (h.c3.add (hy.mul h.c4)))))))

lemma coefficients_contain {N J B C T : Box} {n j b c t : ℝ} (hn : N.Contains n)
    (hj : J.Contains j) (hb : B.Contains b) (hc : C.Contains c) (ht : T.Contains t) :
    (coefficients N J B C T).Contains (coefficients n j b c t) := by
  have h₃ : (3 : Box).Contains 3 := by simpa using Box.contains_nat 3
  have h₅ : (5 : Box).Contains 5 := by simpa using Box.contains_nat 5
  have h₁₀ : (10 : Box).Contains 10 := by simpa using Box.contains_nat 10
  have hd := hn.sub Box.contains_one
  have hl := ((hd.sub (two.mul hj)).mul hb).add hc
  have hb₁ := ((h₃.mul hj).mul hb).add hc
  have hb₂ := ((h₃.mul (hj.pow 2)).mul hb).add ((two.mul hj).mul hc)
  have hb₃ := (((hj.pow 3).mul hb).add ((hj.pow 2).mul hc)).add ht
  constructor
  · exact (((hb₂.add (hd.mul hb₁)).sub (hn.mul hb)).sub
      ((h₁₀.mul (hj.pow 2)).mul hb)).sub ((h₅.mul hj).mul hl)
  · exact (((hb₃.add (hd.mul hb₂)).sub (hn.mul hb₁)).sub
      ((h₁₀.mul (hj.pow 3)).mul hb)).sub ((h₁₀.mul (hj.pow 2)).mul hl)
  · exact (((hd.mul hb₃).sub (hn.mul hb₂)).sub
      ((h₅.mul (hj.pow 4)).mul hb)).sub ((h₁₀.mul (hj.pow 3)).mul hl)
  · exact (((hn.mul hb₃).neg).sub ((hj.pow 5).mul hb)).sub ((h₅.mul (hj.pow 4)).mul hl)
  · exact ((hj.pow 5).mul hl).neg

def Encloses (m : Fin n → ℝ) (p : Array (Quartic Box)) : Prop :=
  ∀ i : Fin n, p[i.val]!.Contains
    (coefficients (n:ℝ) (i.val:ℝ) (moment m i) (linear m i) (cubic m i))

lemma polynomials_enclose {r : Array Numbers} (hr : ∀ i : Fin n, Covers r[i.val]! m i) :
    Encloses m (polynomials n r) := by
  intro i
  rw [polynomials, ofFn_get]
  exact coefficients_contain (Box.contains_nat n) (Box.contains_nat i.val)
    (hr i).B (hr i).C (hr i).T

lemma eval_contains {p : Array (Quartic Box)} (hp : Encloses m p)
    {Y : Box} {y : ℝ} (hy : Y.Contains y)
    (hden : ∀ i : Fin n, 0 < (denominator i.val Y).lo) :
    (evaluate n p Y).Contains (∑ i, errorTerm m i y) := by
  apply total_fin
  intro i
  have hd := (Box.contains_one.add ((Box.contains_nat i.val).mul hy)).pow 5
  exact ((hp i).eval hy).div hd (Or.inr (hden i))

lemma piece_sound {p : Array (Quartic Box)} (hp : Encloses m p)
    {Y : Box} {y : ℝ} (hy : Y.Contains y) (h : pieceOK n p Y = true) :
    (∑ i, errorTerm m i y) < -500 := by
  simp only [pieceOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  have he := eval_contains hp hy (fun i => h.1 i.val i.isLt)
  have ht : Box.val (-500*Box.S) = -500 := by
    rw [Box.val, Int.cast_mul, mul_div_cancel_right₀ _ Box.real_S_pos.ne']
    norm_num
  exact he.2.trans_lt ((Box.val_mono h.2).trans_eq ht)

/-- For any positive number of pieces, including 200, the boxes cover
the closed interval and contain their endpoints. -/
lemma cell_cover {pieces : ℕ} (hp : 0 < pieces) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1/200)) :
    ∃ k < pieces, (cell pieces k).Contains y := by
  have hpos : 0 < (200:ℝ) * pieces := by positivity
  have hr := hy.2
  let a := y * (200*pieces)
  have ha : 0 ≤ a := mul_nonneg hy.1 hpos.le
  have hb : a ≤ pieces := by
    have h := mul_le_mul_of_nonneg_right hr hpos.le
    dsimp [a]
    linarith
  have hcell : ∃ k < pieces, (k:ℝ) ≤ a ∧ a ≤ (k:ℝ)+1 := by
    rcases hb.eq_or_lt with e|h
    · refine ⟨pieces-1, by omega, ?_⟩
      rw [e, Nat.cast_sub hp, Nat.cast_one]
      exact ⟨by linarith, by linarith⟩
    · exact ⟨⌊a⌋₊, (Nat.floor_lt ha).mpr h, Nat.floor_le ha, (Nat.lt_floor_add_one a).le⟩
  obtain ⟨k, hk, hl, hu⟩ := hcell
  have he : (0:ℤ) < 200 * pieces := by positivity
  have h₁ := (Box.contains_rat k _ he).hull_left (Box.rat (k+1) (200*pieces))
  have h₂ := (Box.contains_rat (k+1) _ he).hull_right (Box.rat k (200*pieces))
  refine ⟨k, hk, h₁.1.trans ?_, le_trans ?_ h₂.2⟩
  · push_cast
    exact (div_le_iff₀ hpos).mpr hl
  · push_cast
    exact (le_div_iff₀ hpos).mpr hu

lemma checkPolynomials_sound {p : Array (Quartic Box)} {pieces : ℕ}
    (hp : Encloses m p) (h : checkPolynomials n p pieces = true)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (1/200)) : (∑ i, errorTerm m i y) < -500 := by
  simp only [checkPolynomials, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨k,hk,he⟩ := cell_cover h.1 hy
  exact piece_sound hp he (h.2 k hk)

/-- Exact residual bound conditional only on the specified per-cell and
mass enclosures, the analytic hypotheses, and successful interval tests. -/
theorem check_sound {pieces : ℕ} (hm : ∀ i, 0 < m i) (href : ∀ i, m i.rev = m i)
    (hi : ∀ i, IntegrableOn (K m i) (Ioi 0))
    (hb : ∀ i : Fin n, bm[i.val]!.Contains (m i)) (h : Moments m L R)
    (hcheck : check n bm L R pieces = true) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (1/200)) :
    (∑ i, errorTerm m i y) < -500 :=
  checkPolynomials_sound (polynomials_enclose (numbers_cover hm href hi hb h)) hcheck y hy

end WeightedHilbert.RegularEntrance
