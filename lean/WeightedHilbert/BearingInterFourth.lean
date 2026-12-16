import WeightedHilbert.BearingInterGeometry

/-!
# The fourth-power term at the original sites

For each selected block the first site has at least one thousandth
of its weight. It suffices to keep just these observers in the entrance
estimate for the closed list. The target block stays intact there.
-/
noncomputable section
namespace WeightedHilbert.Bearing.Inter
open Profile Finset RateTravel
open scoped Classical

variable {n : ℕ} {b x y : Fin n → ℝ} {A B : Block b} {u : Fin n → ℂ} {s : Finset (Block b)}

lemma first_weight_le (hb : ∀ i, 0 < b i) (u : Fin n → ℂ) (A : Block b) :
    Profile.sizeOf b u A.first ≤ weightB u A := by
  have ht := single_le_sum (s := univ) (f := A.weights u)
    (fun i _ => size_nonneg hb _ _) (mem_univ (start A))
  simp only [Block.weights,site_start] at ht
  exact ht

lemma weight_mass (hb : ∀ i, 0 < b i) (hs : Selected x b u s) (hB : B ∈ s) :
    weightB u B * radius B ≤ 1000 * mass u B.first := by
  have h₁ := hs.lower B hB (start B)
  rw [Block.weights,site_start,Profile.sizeOf] at h₁
  refine (mul_le_mul_of_nonneg_left (radius_first B) (hs.positive _ hB).le).trans ?_
  rw [← mul_div_assoc] at h₁
  exact (le_div_iff₀ (hb _)).mp h₁

lemma first_sum (hb : ∀ i, 0 < b i) (t : Finset (Block b)) {g : Fin n → ℝ}
    (hg : ∀ i, 0 ≤ g i) : (∑ B ∈ t, g B.first) ≤ ∑ i, g i := by
  rw [← sum_image (f := g) (first_injective hb).injOn]
  exact sum_le_univ_sum_of_nonneg hg

lemma swap (s : Finset (Block b)) (g : Block b → Block b → ℝ) :
    (∑ B ∈ s, ∑ A ∈ s.erase B, g A B) = ∑ A ∈ s, ∑ B ∈ s.erase A, g A B := by
  apply sum_comm'
  intro A B
  simp only [mem_erase]
  tauto

lemma kernel_comparison {w v d D : ℝ} (k : ℕ) (hw : 0 ≤ v) (h : w ≤ 1000*v)
    (hd : 0 < d) (hD : 0 < D) (hdist : d ≤ 100*D) :
    w / D^k ≤ (1000 * 100^k) * (v / d^k) := by
  have ht := pow_le_pow_left₀ hd.le hdist k
  rw [mul_pow] at ht
  rw [← mul_div_assoc,div_le_div_iff₀ (pow_pos hD k) (pow_pos hd k)]
  calc
    _ ≤ (1000*v) * (100^k * D^k) := mul_le_mul h ht (pow_pos hd _).le (by positivity)
    _ = _ := by ring

def fourth (x : Fin n → ℝ) (A B : Block b) :=
  radius B * radius A ^ 3 / (dist (row x A) (row x B))^4

lemma fourth_term (hx : StrictMono x) (hb : Admissible x b) (hy : StrictMono y)
    (hc : ClosedGaps n y b) (hs : Selected x b u s)
    (hA : A ∈ s) (hB : B ∈ s) (hne : A ≠ B) :
    weightB u B * fourth x A B ≤ (1000*100^4) * blockTerm y b u B.first A := by
  have lay := layout hx hb hs
  have hap := lay.disjoint A hA B hB hne
  have hp := (dist_ge hb.pos hap).1
  have hfirst := first_dist hx hb hy hc (lay.regular _ hA) (lay.regular _ hB) hap
  have hout : B.first < A.first ∨ A.last < B.first := by
    rcases order hb.pos hne with h|h
    · exact Or.inr h
    · exact Or.inl ((block_order B).trans_lt h)
  have hd : 0 < blockDist y B.first A := by
    rw [blockDist_eq hy A hout,abs_pos,sub_ne_zero]
    apply hy.injective.ne
    obtain ⟨hl,hr⟩ := entry_bounds B.first A
    omega
  have hdist : blockDist y B.first A ≤ 100 * dist (row x A) (row x B) := by
    refine (inf'_le (fun i => |y i - y B.first|)
      (mem_Icc.mpr ⟨le_rfl,block_order A⟩)).trans ?_
    linarith only [hfirst,hp]
  rw [fourth,blockTerm,if_pos hout,Profile.sizeOf,div_mul_cancel₀ _ (hb.pos _).ne',
    ← mul_div_assoc,← mul_assoc]
  have hm := mass_nonneg u B.first
  have hr := radius_pos hb.pos A
  have ha := hb.pos A.first
  refine kernel_comparison 4 (by positivity) ?_ hd hp hdist
  rw [← mul_assoc (1000:ℝ)]
  exact mul_le_mul (weight_mass hb.pos hs hB) (pow_le_pow_left₀ hr.le (radius_first A) _)
    (by positivity) (by positivity)

lemma blockTerm_nn (hb : ∀ i, 0 < b i) (y : Fin n → ℝ) (u : Fin n → ℂ) (A : Block b) (i : Fin n) :
    0 ≤ blockTerm y b u i A := by
  have hw := size_nonneg hb u i
  have hi := hb i
  have hf := hb A.first
  unfold blockTerm
  split <;> positivity

theorem fourth_sum (hx : StrictMono x) (hb : Admissible x b) (hy : StrictMono y)
    (hc : ClosedGaps n y b) (hs : Selected x b u s) :
    (∑ B ∈ s, ∑ A ∈ s.erase B, weightB u B * fourth x A B) ≤
      (1000*100^4) * blockTravel y b u := by
  rw [swap s (fun A B => weightB u B * fourth x A B),blockTravel,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun A _ _ => mul_nonneg (by norm_num) (sum_nonneg (fun i _ => blockTerm_nn hb.pos y u A i))))
  refine sum_le_sum fun A hA => ?_
  refine (sum_le_sum (fun B hB => fourth_term hx hb hy hc hs hA (mem_erase.mp hB).2
    (mem_erase.mp hB).1.symm)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (first_sum hb.pos _ (blockTerm_nn hb.pos y u A)) (by norm_num)

end WeightedHilbert.Bearing.Inter
