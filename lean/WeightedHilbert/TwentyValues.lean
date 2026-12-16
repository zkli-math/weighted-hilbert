import WeightedHilbert.Necessary

/-!
# The twenty-site witness in Section 3

Indices 0 through 19 correspond to sites 1 through 20. The integer
checks use the common denominator lcm(1,...,20). The Hilbert form
is summed over ordered pairs, with zero diagonal.
-/
noncomputable section
open ComplexConjugate
namespace WeightedHilbert.Twenty

def r (i : Fin 20) : ℤ :=
  #[-10,-4,2,7,11,14,16,18,19,20,20,19,18,16,14,11,7,2,-4,-10][i.val]!

def s (i : Fin 20) : ℤ :=
  #[-10,-16,-18,-17,-15,-13,-10,-8,-5,-2,2,5,8,10,13,15,17,18,16,10][i.val]!

def u (i : Fin 20) : ℂ := ⟨r i,s i⟩

def L : ℤ := 232792560

def massZ (i : Fin 20) : ℤ := (r i)^2 + (s i)^2

def diff (i j : Fin 20) : ℤ := (i.val:ℤ) - j.val

def diagZ (i : Fin 20) : ℤ :=
  (L / (i.val+1:ℤ) + L / (20-i.val:ℤ)) * massZ i

def entryZ (i j : Fin 20) : ℤ :=
  (s i*r j - r i*s j) * (L / diff i j)

theorem symmetry (i : Fin 20) : u i.rev = conj (u i) := by
  have h : ∀ j, r (Fin.rev j) = r j ∧ s (Fin.rev j) = -s j := by decide +kernel
  apply Complex.ext <;> simp [u,(h i).1,(h i).2]

lemma mass_eq (i : Fin 20) : mass u i = (massZ i:ℝ) := by
  simp only [mass, u, Complex.normSq_apply, massZ]
  push_cast
  ring

theorem mass_sum : ∑ i, mass u i = 6766 := by
  have h : ∑ i, massZ i = 6766 := by decide +kernel
  simp only [mass_eq, ← Int.cast_sum, h, Int.cast_ofNat]

theorem weight_sum : W (fun _ => 1) u = 6766 := by
  simpa only [W, weight, div_one] using mass_sum

theorem vector_sum : ∑ i, u i = 186 := by
  have h : ∑ i, r i = 186 ∧ ∑ i, s i = 0 := by decide +kernel
  apply Complex.ext <;> simp [Complex.re_sum,Complex.im_sum,u,← Int.cast_sum,h.1,h.2]

theorem B_value : Complex.normSq (∑ i, u i) / 21 = 11532 / 7 := by
  rw [vector_sum, Complex.normSq_apply]
  norm_num

private lemma quotient (d : ℤ) (h : d ≠ 0 → L/d*d = L) :
    ((L/d:ℤ):ℝ) = (L:ℝ)/d := by
  by_cases hd : d = 0
  · simp [hd]
  rw [eq_div_iff (by exact_mod_cast hd : (d:ℝ) ≠ 0)]
  exact_mod_cast h hd

lemma diag_eq (i : Fin 20) :
    (L:ℝ) * (endWeight 20 i * mass u i) = (diagZ i:ℝ) := by
  have h : ∀ j : Fin 20, L/(j.val+1:ℤ)*(j.val+1:ℤ) = L ∧
      L/(20-j.val:ℤ)*(20-j.val:ℤ) = L := by decide +kernel
  rw [mass_eq, diagZ, Int.cast_mul, Int.cast_add, quotient _ (fun _ => (h i).1),
    quotient _ (fun _ => (h i).2), endWeight]
  push_cast
  ring

theorem diag_value : diag 20 u = 125132991883 / 58198140 := by
  have h : ∑ i, diagZ i = 125132991883 * 4 := by decide +kernel
  have he : (L:ℝ) * diag 20 u = ↑(∑ i, diagZ i) := by
    rw [diag, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => diag_eq i
  rw [h] at he
  norm_num [L] at he
  linarith

lemma entry_eq (i j : Fin 20) :
    (L:ℝ) * (Complex.I * conj (u i) * u j / ((grid 20 i - grid 20 j : ℝ) : ℂ)).re =
      (entryZ i j:ℝ) := by
  have h : ∀ a b, diff a b ≠ 0 → L / diff a b * diff a b = L := by decide +kernel
  rw [entryZ, Int.cast_mul, quotient _ (h i j), Complex.div_ofReal_re,
    grid,grid,add_sub_add_right_eq_sub]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, u, diff]
  push_cast
  ring

theorem hilbert_value : H (grid 20) u = 255333391727 / 14549535 := by
  have h : ∑ i, ∑ j, entryZ i j = 255333391727*16 := by decide +kernel
  have he : (L:ℝ) * H (grid 20) u = ↑(∑ i, ∑ j, entryZ i j) := by
    simp only [H,cForm,Complex.re_sum,Finset.mul_sum,Int.cast_sum,entry_eq]
  rw [h] at he
  norm_num [L] at he
  linarith

theorem values :
    W (fun _ => 1) u = 6766 ∧
    H (grid 20) u = 255333391727 / 14549535 ∧
    exterior (grid 20) (fun _ => 1) (mass u) = 125132991883 / 58198140 ∧
    Complex.normSq (∑ i, u i) / 21 = 11532 / 7 := by
  rw [exterior_grid (by decide : 0 < 20)]
  exact ⟨weight_sum,hilbert_value,diag_value,B_value⟩

end WeightedHilbert.Twenty
