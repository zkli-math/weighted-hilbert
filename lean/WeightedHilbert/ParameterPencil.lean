import WeightedHilbert.DegreeHead

/-!
# Interchanging the roles of the two unknowns

Multiply the equation in the second index by the diagonal in the
first index, and the first equation by the diagonal in the second.
The difference eliminates the level. The row and column at the pair
of added indices are both zero. At that row and column we can restore
the entries from the original pencil, setting the new unknown at their
intersection to zero. In this way the two degree calculations have
exactly the same leading coefficient.
-/
noncomputable section
namespace WeightedHilbert.Degree
open Matrix Polynomial

section General
variable {ι κ K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Field K] {b : Block ι} {c : Block κ} {I t z : K}

def weighted (b : Block ι) (c : Block κ) : Matrix (ι × κ) (ι × κ) GI :=
  Matrix.of fun s t => ⟨0,
    (if s.1 = t.1 then b.d s.1 * c.A s.2 t.2 else 0) -
    (if s.2 = t.2 then c.d s.2 * b.A s.1 t.1 else 0)⟩

omit [Fintype ι] [Fintype κ] in
lemma weighted_at (he : I^2 = -1) (s r : ι × κ) :
    atI I he (weighted b c s r) =
      ((if s.1 = r.1 then (b.d s.1:K) * c.A s.2 r.2 else 0) -
       (if s.2 = r.2 then (c.d s.2:K) * b.A s.1 r.1 else 0)) * I := by
  simp [atI,weighted]

lemma eval_weighted (he : I^2 = -1) (u : ι → K) (v : κ → K) (i : ι) (j : κ) :
    ((weighted b c).map (atI I he) *ᵥ (fun s => u s.1 * v s.2)) (i,j) =
      (b.d i:K) * (I * ∑ l, (c.A j l:K) * v l) * u i -
      (c.d j:K) * (I * ∑ k, (b.A i k:K) * u k) * v j := by
  simp only [mulVec,dotProduct,Matrix.map_apply,weighted_at,Fintype.sum_prod_type,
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

end General

abbrev Pairs := Nodes 42 × Nodes 43

def parameterOff : Matrix Pairs Pairs GI :=
  Matrix.of fun s r => if s = corner ∨ r = corner then offPair left right s r
    else weighted left right s r

def parameterEquation : GI[X] := pencil (diagPair left right) parameterOff

variable {K : Type} [Field K] {I t z : K} {u : Nodes 42 → K} {v : Nodes 43 → K}

lemma weighted_at_corner (he : I^2 = -1) (s : Pairs) :
    atI I he (weighted left right s corner) = 0 := by
  rw [weighted_at]
  rcases s with ⟨(_|i),(_|j)⟩ <;> simp [corner,left,right,block]

lemma off_corner (he : I^2 = -1) (w : Pairs → K) (s : Pairs) :
    (parameterOff.map (atI I he) *ᵥ (fun r => if r = corner then 0 else w r)) s =
    if s = corner then ((offPair left right).map (atI I he) *ᵥ w) s
    else ((weighted left right).map (atI I he) *ᵥ w) s := by
  simp only [mulVec,dotProduct]
  by_cases hs : s = corner
  · rw [if_pos hs,hs]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = corner
    · subst r
      simp [offPair_at,corner,left,right,block]
    · simp [parameterOff,hr]
  · rw [if_neg hs]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = corner
    · simp [hr,weighted_at_corner]
    · simp [parameterOff,hs,hr]

lemma finite_coordinate (hu : u ≠ 0) (ht : t ≠ 0) (h : left.Solves I t z u) :
    ∃ i, u (some i) ≠ 0 := by
  by_contra! hall
  have h₀ := h none
  rw [Fintype.sum_option] at h₀
  simp [left,block,hall,ht] at h₀
  apply hu
  funext i
  cases i with
  | none => exact h₀
  | some i => exact hall i

theorem parameter_zero (he : I^2 = -1) (ht : t ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (h₁ : left.Solves I t z u) (h₂ : right.Solves I t z v) :
    eval₂ (atI I he) t parameterEquation = 0 := by
  rw [parameterEquation,eval_pencil]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  let w : Pairs → K := fun s => u s.1 * v s.2
  refine ⟨fun s => if s = corner then 0 else w s, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := finite_coordinate hu ht h₁
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    intro hf
    have := congrFun hf (some i,j)
    exact mul_ne_zero hi hj (by simpa [w,corner] using this)
  · funext ⟨i,j⟩
    rw [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, mulVec_diagonal,
      Function.comp_apply,diagPair_at,off_corner he w,Pi.zero_apply,smul_eq_mul]
    by_cases h : (i,j) = corner
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (i,j) = (none,none) from h)
      rw [if_pos h,if_pos h]
      unfold w
      rw [eval_offPair,← h₁,← h₂]
      simp only [left,right,block,Int.cast_zero]
      ring
    · rw [if_neg h,if_neg h]
      unfold w
      rw [eval_weighted,← h₁,← h₂]
      ring

lemma parameter_head :
    headMatrix corner (diagPair left right) parameterOff =
    headMatrix corner (diagPair left right) (offPair left right) := by
  apply Matrix.ext
  intro i j
  simp only [headMatrix,parameterOff,Matrix.of_apply]
  split_ifs <;> rfl

lemma parameter_coeff :
    parameterEquation.natDegree ≤ 1890 ∧
    parameterEquation.coeff 1890 = (headMatrix corner (diagPair left right) parameterOff).det := by
  refine pencil_degree (by simp [Nodes]) ?_ ?_
  · apply QuadraticAlgebra.ext <;> simp [diagPair,corner,left,right,block]
  · apply QuadraticAlgebra.ext <;> simp [parameterOff,offPair,corner,left,right,block]

lemma map_head_nonzero {α : Type} [Fintype α] [DecidableEq α] (he : I^2 = -1)
    {d : ℕ} {o : α} {D : α → GI} {B : Matrix α α GI} {f : GI[X]}
    (hh : (headMatrix o (atI I he ∘ D) (B.map (atI I he))).det ≠ 0)
    (hc : f.coeff d = (headMatrix o D B).det) :
    f.map (atI I he) ≠ 0 := by
  intro he'
  have hm := congrArg (fun q : K[X] => q.coeff d) he'
  simp only [coeff_map, hc, coeff_zero] at hm
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_headMatrix] at hm
  exact hh hm

lemma parameter_reduction {p : ℕ} [CharP K p] (hp : 0 < p)
    (hd : diagonalTest p) (hI : I^2 = -1) :
    parameterEquation.map (atI I hI) ≠ 0 := by
  have hm := head_invertible hp hI hd
  refine map_head_nonzero (d := 1890) hI hm ?_
  rw [parameter_coeff.2, parameter_head]

end WeightedHilbert.Degree
