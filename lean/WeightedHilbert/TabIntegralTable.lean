import WeightedHilbert.TabIntegral
import Arithmetic.TabIntegralTableData
import WeightedHilbert.TabRowModel

/-! Connect the integer arrays to the analytic row interface. -/
noncomputable section
open Set
namespace WeightedHilbert.Tab.Steps
open IntCheck

variable {d : Layout} {s : Steps} {i : ℕ} {Y : List ℚ}

lemma check_spec (h : s.check d = true) :
    s.K.size = d.rows.size ∧ s.L.size = d.rows.size ∧
    d.rev.size = d.rows.size ∧ d.flat.size = d.rows.size ∧
    meshOK start s.mesh = true ∧ ∀ i < d.rows.size, s.rowCheck d i = true := by
  simpa [check, List.all_eq_true, and_assoc] using h

lemma row_spec (h : s.check d = true) (hi : i < d.rows.size) :
    d.rev[i]! < d.rows.size ∧ valid s.mesh (s.key i) ∧ valid s.mesh (s.low i) ∧
    ordered (s.low i) (s.key i) = true ∧ (d.flat[i]! = true → s.key i = s.low i) := by
  obtain ⟨_,_,_,_,hm,hr⟩ := check_spec h
  have hh := hr i hi
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, and_assoc] at hh
  obtain ⟨he,hk,hl,ho,hf⟩ := hh
  refine ⟨he, ⟨hm,hk⟩, ⟨hm,hl⟩, ho, ?_⟩
  intro ht
  simpa [ht] using hf

lemma costs_get {mesh : List ℕ} {rows : Array (List ℕ)} (hi : i < rows.size) :
    (costs mesh rows)[i]! = (aUpper mesh rows[i]! : ℤ) := by
  unfold costs
  rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_map, getElem!_pos rows i hi]
  rfl

lemma pack_get {mesh : List ℕ} {rows : Array (List ℕ)} (hi : i < rows.size) :
    (pack mesh rows)[i]! = (area mesh rows[i]!).toArray := by
  unfold pack
  rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_map, getElem!_pos rows i hi]

lemma values_get {rev : Array ℕ} {f g : Array (Array ℕ)} {p m : Array ℕ}
    (hi : i < f.size) :
    (values rev f g p m)[i]! =
      (↑(overhead + (dot f[i]! p + dot f[rev[i]!]! m)),
       ↑(overhead + (dot f[i]! p + dot g[rev[i]!]! m))) := by
  unfold values
  rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_ofFn]

lemma J_get (h : s.check d = true) (hi : i < d.rows.size) (q : ℚ) :
    (s.J d.rev q)[i]! =
      (↑(jUpper q.num.toNat q.den s.mesh (s.key i) (s.key d.rev[i]!)),
       ↑(jUpper q.num.toNat q.den s.mesh (s.key i) (s.low d.rev[i]!))) := by
  obtain ⟨hk,hl,_⟩ := check_spec h
  have hr := (row_spec h hi).1
  have hi' : i < s.K.size := by rwa [hk]
  have hj : d.rev[i]! < s.K.size := by rwa [hk]
  have hj' : d.rev[i]! < s.L.size := by rwa [hl]
  unfold J Packed.J cache
  rw [values_get (by simpa [pack] using hi'), pack_get hi', pack_get hj, pack_get hj']
  rfl

lemma stepData (s : Steps) (h : s.check d = true) (ha : d.A = s.A) (hc : d.C = s.C) :
    d.StepData s.mesh s.key s.low := by
  obtain ⟨hk,hl,_⟩ := check_spec h
  refine ⟨fun i hi => (row_spec h hi).2.1,
    fun i hi => (row_spec h hi).2.2.1,
    fun i hi => (row_spec h hi).2.2.2.1,
    fun i hi => (row_spec h hi).2.2.2.2, ?_, ?_⟩
  · intro i hi
    rw [ha, A, costs_get (by rwa [hk] : i < s.K.size)]
    exact (row_spec h hi).2.1.a_int_le
  · intro i hi
    rw [hc, C, costs_get (by rwa [hl] : i < s.L.size)]
    exact (row_spec h hi).2.2.1.a_int_le

lemma atOne (s : Steps) (h : s.check d = true) :
    d.AtOne s.mesh s.key (s.J d.rev 1) := by
  intro i hi
  rw [J_get h hi]
  obtain ⟨hr,hk,_⟩ := row_spec h hi
  simpa only [Rat.num_one,Rat.den_one,Int.toNat_one] using hk.j_one (row_spec h hr).2.1

lemma chords (s : Steps) (h : s.check d = true) (hy : s.spans Y = true) :
    d.Chords s.mesh s.key s.low Y (s.J d.rev) := by
  intro a b hab ha hlt _ i hi y hx hy'
  have hs : spanOK a.num.toNat a.den b.num.toNat b.den start s.mesh = true :=
    List.all_eq_true.mp hy (a,b) hab
  obtain ⟨hr,hk,_⟩ := row_spec h hi
  obtain ⟨_,h₁,h₂,_⟩ := row_spec h hr
  rw [J_get h hi, J_get h hi]
  exact ⟨hk.j_chord_rat h₁ ha hlt hs hx hy', hk.j_chord_rat h₂ ha hlt hs hx hy'⟩

end WeightedHilbert.Tab.Steps
