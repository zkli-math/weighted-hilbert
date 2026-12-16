import WeightedHilbert.DegreeAffine
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-!
# Eliminating the common parameter

Take solutions of two linear systems with the same level z and
parameter t. The coordinates of their tensor product satisfy a
square linear system in z alone. We use only the coordinate identity,
over both the complex numbers and a field of positive characteristic.
-/
noncomputable section
namespace WeightedHilbert.Degree
open Matrix Polynomial

variable {ι κ K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Field K]

structure Block (ι : Type) where
  d : ι → ℤ
  A : Matrix ι ι ℤ

def Block.Solves (b : Block ι) (I t z : K) (u : ι → K) : Prop :=
  ∀ i, (z * b.d i - t) * u i = I * ∑ j, (b.A i j:K) * u j

def diagPair (b : Block ι) (c : Block κ) (s : ι × κ) : GI :=
  ⟨b.d s.1 - c.d s.2,0⟩

def offPair (b : Block ι) (c : Block κ) : Matrix (ι × κ) (ι × κ) GI :=
  Matrix.of fun s t => ⟨0,
    (if s.1 = t.1 then c.A s.2 t.2 else 0) - (if s.2 = t.2 then b.A s.1 t.1 else 0)⟩

def levelEquation (b : Block ι) (c : Block κ) : GI[X] :=
  pencil (diagPair b c) (offPair b c)

variable {b : Block ι} {c : Block κ} {I t z : K}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma diagPair_at (he : I^2 = -1) (s : ι × κ) :
    atI I he (diagPair b c s) = (b.d s.1:K) - c.d s.2 := by
  simp [atI,diagPair]

omit [Fintype ι] [Fintype κ] in
lemma offPair_at (he : I^2 = -1) (s t : ι × κ) :
    atI I he (offPair b c s t) =
      ((if s.1 = t.1 then (c.A s.2 t.2:K) else 0) -
       (if s.2 = t.2 then (b.A s.1 t.1:K) else 0)) * I := by
  simp [atI,offPair]

lemma eval_offPair (he : I^2 = -1) (u : ι → K) (v : κ → K) (i : ι) (j : κ) :
    ((offPair b c).map (atI I he) *ᵥ (fun s => u s.1 * v s.2)) (i,j) =
      (I * ∑ l, (c.A j l:K) * v l) * u i - (I * ∑ k, (b.A i k:K) * u k) * v j := by
  simp only [mulVec,dotProduct, Matrix.map_apply,offPair_at, Fintype.sum_prod_type,
    sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  congr 1
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem level_zero (he : I^2 = -1) {u : ι → K} {v : κ → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (h₁ : b.Solves I t z u) (h₂ : c.Solves I t z v) :
    eval₂ (atI I he) z (levelEquation b c) = 0 := by
  rw [levelEquation,eval_pencil]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun s => u s.1 * v s.2, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    exact fun h => mul_ne_zero hi hj (congrFun h (i,j))
  · funext ⟨i,j⟩
    rw [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, mulVec_diagonal,
      Function.comp_apply,diagPair_at,eval_offPair,← h₁ i,← h₂ j,Pi.zero_apply,
      smul_eq_mul]
    ring


/-- Independence of the two witnesses. Their parameters need not be
related, even by a reduction map. -/
theorem degree_from_blocks {F : Type} [Field F] [Algebra K F]
    {u : ℝ} {r : K} (hr : r^2 = -1) (s : ℤ) (hs : (s:K) = r)
    {d : ℕ} (hcard : Fintype.card (ι × κ) = d+2) (hd : 0 < d)
    {o : ι × κ} (hod : diagPair b c o = 0) (hoc : offPair b c o o = 0)
    (hhead : (headMatrix o (atI r hr ∘ diagPair b c)
      ((offPair b c).map (atI r hr))).det ≠ 0)
    {T : ℂ} {X : ι → ℂ} {Y : κ → ℂ}
    (hX : X ≠ 0) (hY : Y ≠ 0)
    (hw : b.Solves Complex.I T u X) (hw' : c.Solves Complex.I T u Y)
    {t' z' : F} {U : ι → F} {V : κ → F}
    (hU : U ≠ 0) (hV : V ≠ 0)
    (hz : b.Solves (algebraMap K F r) t' z' U)
    (hz' : c.Solves (algebraMap K F r) t' z' V)
    (hlarge : LargeDegree K z' d) :
    (minpoly ℚ u).natDegree = d := by
  subst r
  let f := levelEquation b c
  have hid : (combine s f).map (algebraMap ℤ K) = f.map (atI (s:K) hr) :=
    map_combine s f hr
  obtain ⟨hl,hc⟩ := pencil_degree hcard hod hoc
  refine degree_of_modular_root hlarge hd (combine s f)
    (combine_real (level_zero Complex.I_sq hX hY hw hw') _) ((combine_le _ _).trans hl) ?_ ?_
  · rw [hid]
    intro he
    have he' := congrArg (fun q : K[X] => q.coeff d) he
    simp only [coeff_map,f,levelEquation, hc, coeff_zero] at he'
    rw [RingHom.map_det, RingHom.mapMatrix_apply,map_headMatrix] at he'
    exact hhead he'
  · have hF : (algebraMap K F (s:K))^2 = -1 := by rw [← map_pow,hr,map_neg,map_one]
    have hh : (algebraMap K F).comp (atI (s:K) hr) =
        atI (algebraMap K F (s:K)) hF := by
      ext a
      simp [atI]
    rw [hid, aeval_def, eval₂_map, hh]
    exact level_zero hF hU hV hz hz'

end WeightedHilbert.Degree

