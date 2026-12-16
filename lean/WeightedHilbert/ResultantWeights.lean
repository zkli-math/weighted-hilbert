import WeightedHilbert.Border

/-!
# The total degree of the two bordered polynomials

A term X^j t^i in D_n has i+j ≤ n. In P_n we normally have i+j ≤ n+1.
At i=0 only the derivative contributes and the bound improves to j ≤ n−1.
This is where the resultant loses two degrees.
-/
noncomputable section
namespace WeightedHilbert.Algebraic
open Matrix Polynomial Finset

def Total (p : Bi) (d : ℕ) : Prop :=
  ∀ i j, (p.coeff i).coeff j ≠ 0 → i+j ≤ d

namespace Total

variable {p q : Bi} {d e : ℕ}

lemma zero (d : ℕ) : Total 0 d := by simp [Total]

lemma constant (r : ℚ) (d : ℕ) : Total (C (C r)) d := by
  intro i j h
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · simp [hi,hj]
    · simp [hi,coeff_C,hj] at h
  · simp [coeff_C,hi] at h

lemma x : Total (C X) 1 := by
  intro i j h
  by_cases hi : i = 0
  · by_cases hj : j = 1
    · simp [hi,hj]
    · simp [hi,coeff_X,Ne.symm hj] at h
  · simp [coeff_C,hi] at h

lemma t : Total X 1 := by
  intro i j h
  by_cases hi : i = 1
  · by_cases hj : j = 0
    · simp [hi,hj]
    · simp [hi,coeff_one,hj] at h
  · simp [coeff_X,Ne.symm hi] at h

lemma add (hp : Total p d) (hq : Total q d) : Total (p+q) d := by
  intro i j h
  by_contra! he
  rw [coeff_add,coeff_add,not_not.mp (mt (hp i j) he.not_ge),
    not_not.mp (mt (hq i j) he.not_ge),add_zero] at h
  exact h rfl

lemma neg (hp : Total p d) : Total (-p) d := by
  intro i j h
  apply hp i j
  simpa using h

lemma sub (hp : Total p d) (hq : Total q d) : Total (p-q) d := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

lemma mul (hp : Total p d) (hq : Total q e) : Total (p*q) (d+e) := by
  intro i j h
  rw [coeff_mul,finset_sum_coeff] at h
  obtain ⟨⟨a,b⟩,hab,h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at h
  obtain ⟨⟨c,r⟩,hcr,h⟩ := exists_ne_zero_of_sum_ne_zero h
  rcases mul_ne_zero_iff.mp h with ⟨h₁,h₂⟩
  have ha : a+b = i := mem_antidiagonal.mp hab
  have hc : c+r = j := mem_antidiagonal.mp hcr
  have hl := hp a c h₁
  have hr := hq b r h₂
  omega

lemma diff (hp : Total p d) {i j : ℕ}
    (h : ((partialLevel p).coeff i).coeff j ≠ 0) : i+j+1 ≤ d := by
  rw [partialLevel_coeff,coeff_derivative] at h
  rw [add_assoc]
  exact hp _ _ (mul_ne_zero_iff.mp h).1

end Total

def Both (z : GaussianBi) (d : ℕ) : Prop := Total z.re d ∧ Total z.im d

namespace Both
variable {d e : ℕ} {u v : GaussianBi}

lemma mul (hu : Both u d) (hv : Both v e) : Both (u*v) (d+e) := by
  change Total (u.re*v.re + (-1:Bi)*u.im*v.im) (d+e) ∧
    Total (u.re*v.im + u.im*v.re + (0:Bi)*u.im*v.im) (d+e)
  have h₁ : (-1:Bi)*u.im*v.im = -(u.im*v.im) := by ring
  have h₂ : (0:Bi)*u.im*v.im = 0 := by ring
  rw [h₁,h₂,add_zero]
  exact ⟨(hu.1.mul hv.1).add (hu.2.mul hv.2).neg,
    (hu.1.mul hv.2).add (hu.2.mul hv.1)⟩

lemma one : Both 1 0 := by
  have h := Total.constant 1 0
  simp only [map_one] at h
  exact ⟨h,Total.zero 0⟩

lemma prod {ι : Type} (s : Finset ι) (f : ι → GaussianBi)
    (h : ∀ i, Both (f i) 1) : Both (∏ i ∈ s, f i) s.card := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one
  | @insert i s hi hs =>
    rw [prod_insert hi, card_insert_of_notMem hi, add_comm]
    exact (h i).mul hs

lemma sum {ι : Type} (s : Finset ι) (f : ι → GaussianBi)
    (h : ∀ i, Both (f i) d) : Both (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction with
  | empty => rw [sum_empty]; exact ⟨Total.zero d,Total.zero d⟩
  | @insert i s hi hs =>
    rw [sum_insert hi]
    exact ⟨(h i).1.add hs.1,(h i).2.add hs.2⟩

lemma sign (s : ℤˣ) (hu : Both u d) : Both (s • u) d := by
  rcases Int.units_eq_one_or s with h|h
  · rwa [h,one_smul]
  · rw [h,Units.smul_def,Units.val_neg,Units.val_one,neg_one_smul]
    exact ⟨hu.1.neg,hu.2.neg⟩

lemma entry {n : ℕ} (i j : Fin n) : Both (formalQ n i j) 1 := by
  rw [formalQ,sub_apply,Matrix.of_apply,diagonal_apply]
  split_ifs
  · exact ⟨(Total.x.sub (Total.t.mul (Total.constant _ 0))).sub (Total.zero _),
      (Total.zero _).sub (Total.constant _ _)⟩
  · exact ⟨(Total.zero _).sub (Total.zero _),(Total.zero _).sub (Total.constant _ _)⟩

end Both

theorem total_D (n : ℕ) : Total (D n) n := by
  suffices Both (formalQ n).det n from this.1
  rw [det_apply]
  apply Both.sum
  intro σ
  apply Both.sign
  simpa using Both.prod univ (fun j : Fin n => formalQ n (σ j) j) (fun _ => Both.entry _ _)

theorem total_P (n : ℕ) : Total (P n) (n+1) := by
  rw [P_eq,Nat.add_comm n 1]
  apply Total.sub
  · exact ((Total.constant _ 0).mul Total.t).mul (total_D n)
  · intro i j h
    have := (total_D n).diff h
    omega

theorem constant_P (n : ℕ) {j : ℕ} (h : ((P n).coeff 0).coeff j ≠ 0) : j+1 ≤ n := by
  rw [P_eq,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul_zero] at h
  simp only [mul_zero,zero_sub,coeff_neg,ne_eq,neg_eq_zero] at h
  simpa using (total_D n).diff h

end WeightedHilbert.Algebraic
