import WeightedHilbert.TabIntegralTailNumbers

/-!
# The tabulated exponents and their exact sums

All profiles have the same tails. The body of the partition consists
of adjacent intervals (l,r]. Endpoint values can be assigned this way
in all rows, since the comparisons and the integral tests are unchanged.
-/
noncomputable section
open MeasureTheory Set
namespace WeightedHilbert.Tab
open Stopping
namespace IntCheck

def point (n d : ℕ) : ℝ := n / (d:ℝ)
def edge (l : ℕ) : ℝ := point l V
def height (h : ℕ) : ℝ := point h N

def body : List ℕ → List ℕ → ℝ → ℝ
  | r::es, h::hs => Warmup.join (edge r) (fun _ => height h) (body es hs)
  | _, _ => large

def stepSum (f : ℝ → ℝ → ℝ → ℝ) : ℕ → List ℕ → List ℕ → ℝ
  | l, r::es, h::hs => f (edge l) (edge r) (height h) + stepSum f r es hs
  | _, _, _ => 0

def sumA (l : ℕ) (es hs : List ℕ) : ℝ :=
  stepSum (fun u v z => F z * (1/u-1/v)) l es hs

def sumP (l : ℕ) (es hs : List ℕ) (y : ℝ) : ℝ :=
  stepSum (fun u v z => z * Warmup.whole u v y) l es hs

def sumM (l : ℕ) (es hs : List ℕ) (y : ℝ) : ℝ :=
  stepSum (fun u v z => z * Warmup.backwardStep u v y) l es hs

def totalJ (es hs ks : List ℕ) (y : ℝ) : ℝ :=
  (overhead:ℝ)/(H*B:ℝ) + (sumP start es hs y + sumM start es ks y)

def valid (es hs : List ℕ) : Prop :=
  meshOK start es = true ∧ heightsOK es hs = true

lemma V_pos : 0 < V := by decide
lemma N_pos : 0 < N := by decide
lemma H_pos : 0 < H := by decide
lemma B_pos : 0 < B := by decide
lemma U_pos : 0 < U := by decide
lemma start_pos : 0 < start := by decide
lemma edge_start : edge start = eps := by norm_num [edge, point, V, start, eps]
lemma edge_stop : edge stop = cap := by norm_num [edge, point, V, stop, cap]

variable {es hs ks : List ℕ} {l r h : ℕ}

lemma point_nonneg (n d : ℕ) : 0 ≤ point n d := by unfold point; positivity

lemma edge_pos (hl : 0 < l) : 0 < edge l := by
  have hv := V_pos
  unfold edge point
  positivity

lemma edge_lt (hlr : l < r) : edge l < edge r :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hlr) (Nat.cast_pos.mpr V_pos)

lemma height_pos (hh : 0 < h) : 0 < height h := by
  have hv := N_pos
  unfold height point
  positivity

lemma mesh_cons : meshOK l (r::es) = true ↔ l < r ∧ meshOK r es = true := by
  simp [meshOK]

lemma heights_cons :
    heightsOK (r::es) (h::hs) = true ↔ 0 < h ∧ heightsOK es hs = true := by
  simp [heightsOK]

lemma heights_length (hh : heightsOK es hs = true) : hs.length = es.length := by
  induction es generalizing hs with
  | nil => cases hs <;> simp_all [heightsOK]
  | cons r es ih =>
    cases hs with
    | nil => simp [heightsOK] at hh
    | cons h hs => simp only [List.length_cons, ih (heights_cons.mp hh).2]

lemma body_ordered (ho : ordered hs ks = true) (v : ℝ) : body es hs v ≤ body es ks v := by
  induction es generalizing hs ks with
  | nil => simp [body]
  | cons r es ih =>
    cases hs with
    | nil =>
      cases ks with
      | nil => exact le_rfl
      | cons => simp [ordered] at ho
    | cons h hs =>
      cases ks with
      | nil => simp [ordered] at ho
      | cons k ks =>
        simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at ho
        rw [body, body, Warmup.join, Warmup.join]
        split
        · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ho.1) (by positivity)
        · exact ih ho.2

lemma body_part (hl : 0 < l) (hm : meshOK l es = true) (hh : heightsOK es hs = true) :
    Part (body es hs) (Ioi (edge l)) (sumA l es hs + farA)
      (fun y => sumP l es hs y + farP) (fun y => sumM l es hs y + farM) := by
  induction es generalizing l hs with
  | nil =>
    have he : l = stop := by simpa [meshOK] using hm
    cases hs with
    | nil =>
      simp only [body, sumA, sumP, sumM, stepSum, zero_add, he, edge_stop]
      exact large_part
    | cons => simp [heightsOK] at hh
  | cons r es ih =>
    cases hs with
    | nil => simp [heightsOK] at hh
    | cons h hs =>
      obtain ⟨hlr,hm'⟩ := mesh_cons.mp hm
      obtain ⟨hh₀,hh'⟩ := heights_cons.mp hh
      have h₁ := step_part (edge_pos hl) (edge_lt hlr).le (height_pos hh₀)
      have h₂ := ih (hl.trans hlr) hm' hh'
      simp only [body, sumA, sumP, sumM, stepSum, add_assoc]
      exact h₁.join h₂ (edge_lt hlr).le

end IntCheck
open IntCheck

/-- One of the two tabulated exponents at a site. -/
def profile (es hs : List ℕ) : ℝ → ℝ := Warmup.join eps small (body es hs)

variable {es hs ks : List ℕ}

lemma profile_mono (ho : ordered hs ks = true) (v : ℝ) :
    profile es hs v ≤ profile es ks v := by
  unfold profile Warmup.join
  split
  · exact le_rfl
  · exact body_ordered ho v

namespace IntCheck

lemma valid.part (h : valid es hs) :
    Part (profile es hs) (Ioi 0) (nearA + (sumA start es hs + farA))
      (fun y => nearP + (sumP start es hs y + farP))
      (fun y => nearM + (sumM start es hs y + farM)) := by
  have h₀ := body_part start_pos h.1 h.2
  rw [edge_start] at h₀
  exact small_part.join h₀ eps_pos.le

lemma valid.pos (h : valid es hs) : ∀ v, 0 < v → 0 < profile es hs v := h.part.pos

lemma valid.int (h : valid es hs) : IntegrableOn (profile es hs) (Ioi 0) := h.part.mass

lemma valid.cost_int (h : valid es hs) :
    IntegrableOn (fun v => F (profile es hs v)/v^2) (Ioi 0) := h.part.int

lemma valid.charge_le (h : valid es hs) :
    charge (profile es hs) ≤ (tailA:ℝ)/N + sumA start es hs := by
  apply h.part.A.trans
  linarith only [tailA_bound]

lemma valid.passing_le (h : valid es hs) (h' : valid es ks)
    {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    passing (profile es hs) (profile es ks) y ≤ totalJ es hs ks y := by
  apply (h.part.passing_le h'.part hy).trans
  unfold totalJ
  linarith only [overhead_bound]

end IntCheck
end WeightedHilbert.Tab
