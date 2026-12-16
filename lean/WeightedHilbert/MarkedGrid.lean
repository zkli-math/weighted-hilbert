import WeightedHilbert.MarkedPieces

/-!
# Four sites of zero mass

In unit coordinates the extra sites are -δ, 0, n+1 and n+1+δ.
The first and last occupied intervals extend the old interval by 2δ
on each side. All the radii are true nearest distances.
-/
noncomputable section
open Set
namespace WeightedHilbert.Insertion.Endpoints
open Strings

abbrev Index (n : ℕ) := Fin n ⊕ (Bool × Bool)

variable {n : ℕ} {δ : ℝ}

def site (n : ℕ) (δ : ℝ) : Index n → ℝ :=
  Sum.elim (grid n) (fun k => if k.1 then (n:ℝ)+1+(if k.2 then δ else 0)
    else if k.2 then -δ else 0)

def radius (n : ℕ) (δ : ℝ) : Index n → ℝ :=
  Sum.elim (fun _ => 1) (fun _ => δ)

def fill (u : Fin n → ℂ) : Index n → ℝ := Sum.elim (mass u) (fun _ => 0)

theorem separate (hd : δ ∈ Ioo 0 σ) (i : Fin n) (j : Bool × Bool) :
    1 ≤ |grid n i - site n δ (.inr j)| := by
  have h₁ : 1 ≤ grid n i := by unfold grid; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have h₂ : grid n i ≤ n := by unfold grid; exact_mod_cast i.isLt
  rcases j with ⟨_|_,_|_⟩ <;> simp [site] <;>
    first | exact (show (1:ℝ) ≤ _ by linarith only [hd.1,h₁,h₂]).trans (le_abs_self _)
          | exact (show (1:ℝ) ≤ _ by linarith only [hd.1,h₁,h₂]).trans (neg_le_abs _)

theorem nearest (hn : 2 ≤ n) (hd : δ ∈ Ioo 0 σ) :
    Nearest (site n δ) (radius n δ) := by
  have hd₀ := hd.1
  have hd₁ := hd.2.trans sigma_lt_one
  have hn' : 0 ≤ (n:ℝ) := by positivity
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (i|i)
    · exact one_pos
    · exact hd₀
  · rintro (i|i) (j|j) h
    · exact (grid_admissible n).sep i j fun e => h (congrArg Sum.inl e)
    · exact separate hd i j
    · rw [abs_sub_comm]
      exact hd₁.le.trans (separate hd j i)
    · rcases i with ⟨_|_,_|_⟩ <;> rcases j with ⟨_|_,_|_⟩ <;>
        simp only [radius,site,Sum.elim_inr,Sum.inr.injEq,ne_eq,Prod.mk.injEq,
          Bool.false_eq_true,if_true,if_false] at * <;>
        first | contradiction | linarith [le_abs_self δ] |
          apply le_trans _ (le_abs_self _); linarith |
          apply le_trans _ (neg_le_abs _); linarith
  · rintro (i|⟨j,k⟩)
    · obtain ⟨i',hh,he⟩ := (grid_nearest hn).attains i
      exact ⟨Sum.inl i',fun e => hh (Sum.inl.inj e),he⟩
    · refine ⟨Sum.inr (j,!k),by cases k <;> simp,?_⟩
      cases j <;> cases k <;> simp [site,radius,abs_of_pos hd₀]

def padded (hn : 2 ≤ n) (hd : δ ∈ Ioo 0 σ) (u : Fin n → ℂ) : Family (Index n) where
  x := site n δ
  b := radius n δ
  m := fill u
  adm := (nearest hn hd).toAdmissible
  nn := Sum.rec (mass_nonneg u) (fun _ => le_rfl)

theorem measured (hn : 2 ≤ n) (hd : δ ∈ Ioo 0 σ) (u : Fin n → ℂ)
    (ha : n = 42 ∨ n = 43) :
    Pieces (padded hn hd u) (if n = 42 then ∑ i, mass u i else 0)
      (if n = 43 then ∑ i, mass u i else 0) := by
  have hw : weight (radius n δ) (fill u) = ∑ i, mass u i := by
    simp [weight,Fintype.sum_sum_type,radius,fill]
  refine ⟨nearest hn hd,?_,fun _ => n,?_,?_,?_⟩
  · change weight (radius n δ) (fill u) = _
    rw [hw]
    rcases ha with ha|ha <;> simp [ha]
  · rintro (i|j) hi
    · refine ⟨ha,1,0,.inr (false,false),.inr (true,false),Sum.inl,one_pos,?_,?_,?_,?_,?_,i,rfl⟩
      · rfl
      · simpa [padded,radius] using hd.2
      · simp [padded,site]
      · simpa [padded,radius] using hd.2
      · intro j
        simp [padded,site,radius]
    · exact (hi rfl).elim
  · by_cases h : n = 42 <;> simp [labeledWeight,padded,h,Fintype.sum_sum_type,radius,fill]
  · by_cases h : n = 43 <;> simp [labeledWeight,padded,h,Fintype.sum_sum_type,radius,fill]

end WeightedHilbert.Insertion.Endpoints
