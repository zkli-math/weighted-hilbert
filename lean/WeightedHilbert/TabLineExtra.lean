import WeightedHilbert.TabLineProfile

/-!
# Evaluation at one half and the constant boundary profile
-/
noncomputable section
namespace WeightedHilbert.Tab

variable {X : List ℚ} {V : List ℤ}

private theorem last_knot {a : ℚ} {u : ℤ} {xs : List ℚ} {vs : List ℤ}
    (h : lineSteps (a::xs) (u::vs) = true) : ((a::xs).getLast! : ℝ) = 1/2 := by
  induction xs generalizing a u vs with
  | nil =>
    cases vs with
    | nil =>
      simp only [lineSteps,decide_eq_true_eq] at h
      simp [List.getLast!_eq_getLast?_getD,h.1]
    | cons => simp [lineSteps] at h
  | cons b xs ih =>
    cases vs with
    | nil => simp [lineSteps] at h
    | cons v vs =>
      rw [lineSteps,Bool.and_eq_true] at h
      simpa only [List.getLast!_eq_getLast?_getD,List.getLast?_cons_cons] using ih h.2

theorem line_half (h : lineCheck X V = true) :
    line X V (1/2) = (V.getLast! : ℝ)/10^13 := by
  have hlen := line_length h
  have hh := h
  simp only [lineCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hlast : (X.getLast! : ℝ) = 1/2 ∧ 0 < X.length := by
    cases X with
    | nil => simp at hh
    | cons a xs =>
      cases V with
      | nil => simp at hh
      | cons u vs => exact ⟨last_knot hh.2,by simp⟩
  rw [← hlast.1]
  have e := line_node h (i := X.length-1) (by omega)
  simpa only [List.getLast!_eq_getLast?_getD,List.getLast?_eq_getElem?,
    List.getElem!_eq_getElem?_getD,hlen] using e

private theorem line_const_steps {a : ℚ} {u : ℤ} {xs : List ℚ} {vs : List ℤ} {d : ℤ}
    (h : lineSteps (a::xs) (u::vs) = true) (hv : ∀ v ∈ u::vs, v = d) (z : ℝ) :
    line (a::xs) (u::vs) z = (d:ℝ)/10^13 := by
  induction xs generalizing a u vs with
  | nil =>
    cases vs with
    | nil => simp [line,hv u (by simp)]
    | cons => simp [lineSteps] at h
  | cons b xs ih =>
    cases vs with
    | nil => simp [lineSteps] at h
    | cons v vs =>
      simp only [lineSteps,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [line]
      split
      · have hab : (a:ℝ) < b := by exact_mod_cast h.1.1
        rw [hv u (by simp),hv v (by simp),chord,div_eq_iff (sub_pos.mpr hab).ne']
        ring
      · exact ih h.2 (fun _ e => hv _ (List.mem_cons_of_mem _ e))

theorem line_constant {d : ℤ} (h : lineCheck X V = true) (hv : ∀ v ∈ V, v = d) (z : ℝ) :
    line X V z = (d:ℝ)/10^13 := by
  simp only [lineCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  cases X with
  | nil => simp at h
  | cons a xs =>
    cases V with
    | nil => simp at h
    | cons u vs => exact line_const_steps h.2 hv z

end WeightedHilbert.Tab
