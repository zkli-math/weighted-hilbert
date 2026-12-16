import Arithmetic.TabIntegralJData
import WeightedHilbert.TabIntegralStep
import WeightedHilbert.Dot

/-! D.3 and D.4. Enclose the passing integrals by the integer dot products. -/
noncomputable section
open Set
namespace WeightedHilbert.Tab.IntCheck

variable {n d a b l : ℕ} {es hs ks : List ℕ} {x : ℝ}

lemma product_sum_bound (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℕ)
    (hw : ∀ i j, i < j → f (edge i) (edge j) ≤ (edge j-edge i) * point (w i j) B)
    (hm : meshOK l es = true) (hh : heightsOK es hs = true) :
    stepSum (fun i j z => z * f i j) l es hs ≤
      point ((areas l es hs).zipWith (· * ·) (onMesh w l es)).sum (H*B) := by
  induction es generalizing l hs with
  | nil => simp [stepSum, areas, point_zero]
  | cons r es ih =>
    cases hs with
    | nil => simp [heightsOK] at hh
    | cons h hs =>
      obtain ⟨hlr,hm'⟩ := mesh_cons.mp hm
      have ht := ih hm' (heights_cons.mp hh).2
      rw [stepSum, areas, onMesh, List.zipWith_cons_cons, List.sum_cons, ← point_add]
      exact add_le_add (bound_product h hlr (hw l r hlr)) ht

lemma valid.totalJ_le (h : valid es hs) (k : valid es ks) (n : ℕ) (hd : 0 < d) :
    totalJ es hs ks (point n d) ≤ point (jUpper n d es hs ks) (H*B) := by
  simp only [jUpper, Dot.spec, ← point_add]
  unfold totalJ
  apply add_le_add
  · simp only [point, Nat.cast_mul, le_refl]
  apply add_le_add
  · exact product_sum_bound (fun i j => Warmup.whole i j (point n d))
      (kpStep n d) (fun _ _ h => kp_bound hd h) h.1 h.2
  · exact product_sum_bound (fun i j => Warmup.backwardStep i j (point n d))
      (kmStep n d) (fun _ _ h => km_bound hd h) k.1 k.2

lemma valid.j_le (h : valid es hs) (k : valid es ks) (hd : 0 < d)
    (hy : point n d ∈ Ioc (0:ℝ) 1) :
    passing (profile es hs) (profile es ks) (point n d) ≤
      point (jUpper n d es hs ks) (H*B) :=
  (h.passing_le k hy).trans (h.totalJ_le k _ hd)

/-- The left endpoint may be zero. The finite bound there uses the
continuous extension of the step contributions, with both kernels included. -/
lemma valid.j_chord (h : valid es hs) (k : valid es ks) (hd : 0 < d) (hb : 0 < b)
    (hspan : spanOK n d a b start es = true) (hlt : point n d < point a b)
    (hx : x ∈ Icc (point n d) (point a b)) (hy : x ∈ Ioc (0:ℝ) 1) :
    passing (profile es hs) (profile es ks) x ≤
      chord (point n d) (point a b) (point (jUpper n d es hs ks) (H*B))
        (point (jUpper a b es hs ks) (H*B)) x :=
  h.chord_le k hd hb hspan hlt (h.totalJ_le k _ hd) (h.totalJ_le k _ hb) hx hy

lemma point_rat {q : ℚ} (hq : 0 ≤ q) : point q.num.toNat q.den = (q:ℝ) := by
  rw [point, Rat.cast_def]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)

lemma point_J (k : ℕ) : point k (H*B) = ((k:ℤ):ℝ)/2^74 := by
  norm_num [point,H,B]

lemma valid.j_chord_rat (h : valid es hs) (k : valid es ks) {p q : ℚ}
    (hp : 0 ≤ p) (hpq : p < q)
    (hspan : spanOK p.num.toNat p.den q.num.toNat q.den start es = true)
    (hx : x ∈ Icc (p:ℝ) (q:ℝ)) (hy : x ∈ Ioc (0:ℝ) 1) :
    passing (profile es hs) (profile es ks) x ≤ chord (p:ℝ) (q:ℝ)
      ((↑(jUpper p.num.toNat p.den es hs ks : ℤ):ℝ)/2^74)
      ((↑(jUpper q.num.toNat q.den es hs ks : ℤ):ℝ)/2^74) x := by
  have hq := hp.trans hpq.le
  have hlt : point p.num.toNat p.den < point q.num.toNat q.den := by
    rw [point_rat hp, point_rat hq]
    exact_mod_cast hpq
  have hx' : x ∈ Icc (point p.num.toNat p.den) (point q.num.toNat q.den) := by
    rwa [point_rat hp,point_rat hq]
  simpa only [point_rat hp,point_rat hq,point_J] using
    h.j_chord k p.den_pos q.den_pos hspan hlt hx' hy

lemma valid.j_one (h : valid es hs) (k : valid es ks) :
    passing (profile es hs) (profile es ks) 1 ≤
      (↑(jUpper 1 1 es hs ks : ℤ):ℝ)/2^74 := by
  have he : point 1 1 = 1 := by simp [point]
  have hy : point 1 1 ∈ Ioc (0:ℝ) 1 := by simp [he]
  simpa only [he,point_J] using h.j_le k (by decide) hy

end WeightedHilbert.Tab.IntCheck
