import WeightedHilbert.BearingLocal

/-!
# One label for each marked block and each unmarked site

The key is the first site of the block or the site itself when
unmarked. The residues modulo 43 are distinct within a marked
block because its length is at most 43.
-/
noncomputable section
open Finset
open scoped Classical
namespace WeightedHilbert.Bearing.Band.Local.Draw
open Profile

variable {n : ℕ} {b : Fin n → ℝ} {i j : Fin n}

abbrev Labels (n : ℕ) := Fin n → Fin 43

def key (b : Fin n → ℝ) (i : Fin n) : Fin n :=
  if h : ∃ B : Block b, ∃ p, B.site p = i then h.choose.first else i

def code (i : Fin n) : Fin 43 := ⟨i.val % 43,Nat.mod_lt _ (by decide)⟩

def sites (b : Fin n → ℝ) (l : Labels n) : Finset (Fin n) :=
  univ.filter fun i => l (key b i) = code i

lemma site_mem {l : Labels n} : i ∈ sites b l ↔ l (key b i) = code i := by
  simp only [sites,mem_filter,mem_univ,true_and]

lemma key_on (hb : ∀ k, 0 < b k) (B : Block b) (p : Fin B.len) :
    key b (B.site p) = B.first := by
  have h : ∃ A : Block b, ∃ q, A.site q = B.site p := ⟨B,p,rfl⟩
  obtain ⟨q,hq⟩ := h.choose_spec
  have he := B.unique hb h.choose p ((h.choose.bounds q).1.trans hq.le)
    (hq.ge.trans (h.choose.bounds q).2)
  rw [key,dif_pos h]
  exact congrArg Block.first he.symm

lemma key_cases (b : Fin n → ℝ) (i : Fin n) :
    key b i = i ∨ ∃ (B : Block b) (p : Fin B.len), B.site p = i ∧ B.first = key b i := by
  unfold key
  split_ifs with h
  · obtain ⟨p,hp⟩ := h.choose_spec
    exact Or.inr ⟨h.choose,p,hp,rfl⟩
  exact Or.inl rfl

lemma key_ne (hb : ∀ k, 0 < b k) (hne : i ≠ j) (h : ¬ Out.Same b i j) :
    key b i ≠ key b j := by
  intro he
  rcases key_cases b i with hi | ⟨A,p,hp,ha⟩ <;>
    rcases key_cases b j with hj | ⟨B,q,hq,hb'⟩
  · exact hne (hi.symm.trans (he.trans hj))
  · exact h ⟨B,Inter.start B,q,(Inter.site_start B).trans (hb'.trans (he.symm.trans hi)),hq⟩
  · exact h ⟨A,p,Inter.start A,hp,(Inter.site_start A).trans (ha.trans (he.trans hj))⟩
  · have eq : A = B := Inter.first_injective hb (ha.trans (he.trans hb'.symm))
    subst B
    exact h ⟨A,p,q,hp,hq⟩

lemma codes_differ (hne : i ≠ j) (h : Out.Same b i j) : code i ≠ code j := by
  obtain ⟨B,p,q,rfl,rfl⟩ := h
  intro he
  have hv := congrArg Fin.val he
  simp only [code,Block.val] at hv
  have hl := B.active
  have hpq : p = q := Fin.ext (by omega)
  exact hne (congrArg B.site hpq)

lemma single (hb : ∀ k, 0 < b k) (l : Labels n) : Single b (sites b l) := by
  intro i hi j hj hne h
  have hd := codes_differ hne h
  obtain ⟨B,p,q,rfl,rfl⟩ := h
  rw [site_mem,key_on hb] at hi hj
  exact hd (hi.symm.trans hj)

def masked (b : Fin n → ℝ) (u : Fin n → ℂ) (l : Labels n) (i : Fin n) :=
  if l (key b i) = code i then u i else 0

lemma onList (b : Fin n → ℝ) (u : Fin n → ℂ) (l : Labels n) :
    OnList (masked b u l) (sites b l) := by
  intro i hi
  exact site_mem.mpr (of_not_not (fun he => hi (if_neg he)))

end WeightedHilbert.Bearing.Band.Local.Draw
