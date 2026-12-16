import Mathlib.Analysis.Polynomial.Basic
import WeightedHilbert.AlgebraicCells
import WeightedHilbert.AlgebraicEigen

/-!
# Counting all complex roots by disjoint real intervals

Appendix A. Each change of sign gives a distinct real root. Comparing
their number to the degree exhausts the multiset of complex roots,
and also proves that every root is simple.
-/
noncomputable section
open Set Polynomial
namespace WeightedHilbert.Isolation
open Algebraic

def band : Set ℝ := Icc (31581133/10000000) (31581134/10000000)

def interval (s : ℕ) : Set ℝ :=
  Ioo ((s:ℝ)/1000) (((s:ℝ)+1)/1000)

variable {n s r : ℕ} {x t : ℝ} {p : Polynomial ℂ}

lemma interval_pos (ht : t ∈ interval s) : 0 < t :=
  lt_of_le_of_lt (by positivity) ht.1

lemma interval_unique (hs : t ∈ interval s) (hr : t ∈ interval r) : s = r := by
  rcases lt_trichotomy s r with h|h|h
  · have hle : (s:ℝ)+1 ≤ r := by exact_mod_cast h
    linarith only [hle,hs.2,hr.1]
  · exact h
  · have hle : (r:ℝ)+1 ≤ s := by exact_mod_cast h
    linarith only [hle,hr.2,hs.1]

lemma root_in_interval
    (him : ∀ t : ℝ, (p.eval (t:ℂ)).im = 0)
    (hs : (p.eval (↑((s:ℝ)/1000) : ℂ)).re *
      (p.eval (↑(((s:ℝ)+1)/1000) : ℂ)).re < 0) :
    ∃ t ∈ interval s, p.eval (t:ℂ) = 0 := by
  let f := fun t : ℝ => (p.eval (t:ℂ)).re
  have hf : Continuous f :=
    Complex.continuous_re.comp (p.continuous.comp Complex.continuous_ofReal)
  have hle : (s:ℝ)/1000 ≤ ((s:ℝ)+1)/1000 := by linarith
  have h : (0:ℝ) ∈ f '' interval s := by
    rcases mul_neg_iff.mp hs with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact intermediate_value_Ioo' hle hf.continuousOn ⟨h2,h1⟩
    · exact intermediate_value_Ioo hle hf.continuousOn ⟨h1,h2⟩
  obtain ⟨t,ht,hf'⟩ := h
  exact ⟨t,ht,Complex.ext hf' (him t)⟩

structure Accounts (n : ℕ) (p : Polynomial ℂ) : Prop where
  complete : ∀ z : ℂ, p.eval z = 0 → ∃ s ∈ cells n, ∃ t ∈ interval s, (t:ℂ) = z
  unique : ∀ s ∈ cells n, ∃! t : ℝ, t ∈ interval s ∧ p.eval (t:ℂ) = 0
  simple : p.roots.Nodup

theorem accounts (hn : n = 42 ∨ n = 43) (hd : p.natDegree = n+1)
    (hi : ∀ s ∈ cells n, ∃ t ∈ interval s, p.eval (t:ℂ) = 0) : Accounts n p := by
  classical
  let S := (cells n).toFinset
  have hm (s : S) : s.val ∈ cells n := List.mem_toFinset.mp s.property
  choose f hf using (fun s : S => hi _ (hm s))
  let g := fun s : S => (f s : ℂ)
  have hg : Function.Injective g := by
    intro i j he
    have h := (hf i).1
    rw [Complex.ofReal_injective he] at h
    exact Subtype.ext (interval_unique h (hf j).1)
  have hp : p ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hd
    omega
  have hsub : Finset.univ.image g ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hf s).2)
  have hcard : (Finset.univ.image g).card = p.natDegree := by
    rw [Finset.card_image_of_injective _ hg,Finset.card_univ,Fintype.card_coe,hd]
    exact (List.toFinset_card_of_nodup (cells_nodup hn)).trans (cells_length hn)
  have heq := Finset.eq_of_subset_of_card_le hsub
    (p.roots.toFinset_card_le.trans (p.card_roots'.trans_eq hcard.symm))
  have hget (z : ℂ) (hz : p.eval z = 0) : ∃ s : S, (f s:ℂ) = z := by
    have h : z ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz)
    rw [← heq] at h
    obtain ⟨s,_,hs⟩ := Finset.mem_image.mp h
    exact ⟨s,hs⟩
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨s,hs⟩ := hget z hz
    exact ⟨s.val,hm s,f s,(hf s).1,hs⟩
  · intro s hs
    let i : S := ⟨s,List.mem_toFinset.mpr hs⟩
    refine ⟨f i,hf i,?_⟩
    rintro t ⟨ht,hz⟩
    obtain ⟨j,hj⟩ := hget t hz
    have hji : j = i := Subtype.ext
      (interval_unique (Complex.ofReal_injective hj ▸ (hf j).1) ht)
    exact (Complex.ofReal_injective hj).symm.trans (congrArg f hji)
  · rw [Multiset.toFinset_card_eq_card_iff_nodup.symm]
    apply le_antisymm p.roots.toFinset_card_le
    rw [← heq,hcard]
    exact p.card_roots'

/-- The two lists share only the interval numbered 964. -/
theorem common {q : Polynomial ℂ} (hp : Accounts 42 p) (hq : Accounts 43 q)
    {z : ℂ} (hpz : p.eval z = 0) (hqz : q.eval z = 0) :
    ∃ t ∈ interval 964, (t:ℂ) = z := by
  obtain ⟨i,hi,t,ht,rfl⟩ := hp.complete z hpz
  obtain ⟨j,hj,u,hu,he⟩ := hq.complete t hqz
  have he' := Complex.ofReal_injective he
  subst u
  have hij := interval_unique ht hu
  subst j
  exact ⟨t,cells_common hi hj ▸ ht,rfl⟩

end WeightedHilbert.Isolation
