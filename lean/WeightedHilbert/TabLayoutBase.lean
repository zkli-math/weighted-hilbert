import Arithmetic.TabLayoutData
import WeightedHilbert.TabRowModel
import WeightedHilbert.TabLineExtra

/-!
# Basic checks on prices, profiles and reverse rows

The common shape verification is shared by the list and polynomial
checks. In the latter it identifies the real functions used to compute
the univariate inequalities.
-/
namespace WeightedHilbert.Tab

noncomputable section
open Set
namespace Layout
open Strings

structure Coherent (d : Layout) : Prop where
  knots : ∀ x ∈ d.X, x ∈ Icc (0:ℚ) (1/2)
  M0 : d.M[0]! = 60600957202895
  M2 : d.M[2]! = (d.M[2]!.num : ℚ)
  Z0 : ∀ v ∈ d.Z[0]!.toList, v = 60600957202895
  ends : ∀ z < 4, lineCheck d.X d.Z[z]!.toList = true
  rows : ∀ i < d.rows.size, lineCheck d.X d.rows[i]!.V.toList = true
  rev : ∀ i < d.rows.size, d.rev[i]! < d.rows.size
  inv : ∀ i < d.rows.size, d.rev[d.rev[i]!]! = i
  budget : ∀ i < d.rows.size, d.price[i]! + d.price[d.rev[i]!]! ≤ 2*99215055000000
  allow : ∀ i < d.rows.size, d.rows[i]!.allow = d.price[i]!-d.A[i]!

variable {d : Layout} {mesh : List ℕ} {K L : ℕ → List ℕ}
  {Y : List ℚ} {J : ℚ → D4Values} {J₁ : D4Values}

theorem coherent (h : d.basicCheck = true) : d.Coherent := by
  simp only [basicCheck,commonCheck,rowCheck,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨_,hm⟩,hz⟩,hx⟩,he⟩,hr⟩ := h
  exact ⟨hx,hm.1,hm.2,hz,he,fun i hi => (hr i hi).2,fun i hi => (hr i hi).1.1,
    fun i hi => (hr i hi).1.2.1,fun i hi => (hr i hi).1.2.2.1,
    fun i hi => (hr i hi).1.2.2.2⟩

theorem Coherent.ends_valid (h : d.Coherent) : EndValid d.ends (Tab.knots d.X) := by
  refine ⟨fun a => profile_of_lineCheck (h.ends a.val a.isLt),?_,?_⟩
  · change (d.M[0]! : ℝ)/10^13 = D₀
    rw [h.M0,D₀]
    norm_num
  · intro z _
    change line d.X d.Z[0]!.toList z = D₀
    rw [line_constant (h.ends 0 (by decide)) h.Z0,D₀]
    norm_num

theorem Coherent.bridge (h : d.Coherent) (hc : d.Chords mesh K L Y J) :
    D4Bridge d.toD4Input (d.row mesh K L) (fun i => d.rev[i]!) Y J :=
  ⟨h.knots,fun i hi => ⟨h.rows i hi,rfl,rfl⟩,h.ends,hc⟩

theorem bridge_of_d12 (h : d12Check d J₁ = true) (hc : d.Chords mesh K L Y J) :
    D4Bridge d.toD4Input (d.row mesh K L) (fun i => d.rev[i]!) Y J :=
  (coherent (Bool.and_eq_true_iff.mp h).1).bridge hc

variable {i : ℕ}

theorem Coherent.price (h : d.Coherent) (hi : i < d.rows.size) :
    (d.row mesh K L i).T + (d.row mesh K L d.rev[i]!).T ≤ 2*T₀ := by
  have hb : (d.price[i]!:ℝ) + d.price[d.rev[i]!]! ≤ 2*99215055000000 := by
    exact_mod_cast h.budget i hi
  simp only [row,T₀]
  linarith only [hb]

theorem Coherent.reserve (h : d.Coherent) (hi : i < d.rows.size) :
    (d.rows[i]!.allow : ℝ)/10^13 = (d.row mesh K L i).T - (d.row mesh K L i).A := by
  rw [h.allow i hi,Int.cast_sub,sub_div]
  rfl

theorem Coherent.M2_real (h : d.Coherent) :
    (d.M[2]!.num:ℝ)/10^13 = d.ends.M 2 := by
  change (d.M[2]!.num:ℝ)/10^13 = (d.M[2]!:ℝ)/10^13
  exact congrArg (fun t : ℝ => t/10^13) ((Rat.cast_intCast _).symm.trans
    (congrArg (fun t : ℚ => (t : ℝ)) h.M2.symm))

end Layout
end
end WeightedHilbert.Tab
