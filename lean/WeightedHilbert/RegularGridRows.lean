import Arithmetic.RegularGridRowsData
import WeightedHilbert.RegularGridKernelRange
import WeightedHilbert.RegularMoment
import WeightedHilbert.RegularEntranceBox
import WeightedHilbert.BoxDot

/-!
# Certification of the cached moment rows

The same array contains the moments used for the entrance calculation and the
quantized scalar products used for the profile tests.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace WeightedHilbert.RegularGrid

open Stopping Regular

open Box (Triple)
open RegularMoment (point left right point_lt point_nonneg)

variable {n : ℕ} {m : Fin n → ℝ} {bm : Array Box}

lemma all_range {k : ℕ} {p : ℕ → Bool} (h : (Array.range k).all p = true) :
    ∀ i < k, p i = true := by
  intro i hi
  have h' := Array.all_eq_true.mp h i (by simpa using hi)
  rwa [Array.getElem_range] at h'

lemma map_range_get {α : Type} [Inhabited α] (f : ℕ → α)
    {i : ℕ} (hi : i < n) : ((Array.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_map, Array.getElem_range]

lemma vec_size (f : ℕ → Triple) : (vec f).size = 608 := by
  simp [vec, vGrid]

lemma vec_get (f : ℕ → Triple) {k : ℕ} (hk : k < 608) :
    (vec f)[k]! = f k := map_range_get f hk

lemma rows_get (n : ℕ) (bm : Array Box) (i : Fin n) :
    (rows n bm)[i.val]! = vec (momentVec n bm i.val) :=
  map_range_get (fun j => vec (momentVec n bm j)) i.isLt

lemma cache_rows_get (n : ℕ) (bm : Array Box) (i : Fin n) :
    (cache (rows n bm))[i.val]! = prepare (momentVec n bm i.val) := by
  rw [cache, rows, Array.map_map, map_range_get _ i.isLt]
  rfl

lemma cache_rows_ok (h : allValid (cache (rows n bm)) = true) (i : Fin n) :
    (prepare (momentVec n bm i.val)).ok = true := by
  rw [← cache_rows_get, getElem!_pos _ _ (by simp [cache, rows])]
  exact Array.all_eq_true.mp h _ _

lemma contains_positive {X : Box} {x : ℝ} (hx : X.Contains x) (hn : 0 ≤ x) :
    (positivePart X).Contains x := by
  simp only [positivePart, Box.Contains, Box.val_max, Box.val_zero]
  exact ⟨max_le hn hx.1, hx.2.trans (le_max_right _ _)⟩

structure Moment (m : Fin n → ℝ) (i : Fin n) (k : ℕ) (A : Triple) : Prop where
  lo : A.x.Contains (left m i (point k) (point (k+1)))
  hi : A.y.Contains (right m i (point k) (point (k+1)))
  cut : 1/2 ≤ point k → ∀ v ∈ Ioo (point k) (point (k+1)), A.z.Contains (K m i v)

theorem moment_ok (hn : n ≤ 55) (hm : ∀ i, 0 < m i)
    (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j)) (ok : rowsOK n bm = true)
    (i : Fin n) (k : ℕ) (hk : k < 608) : Moment m i k (momentVec n bm i.val k) := by
  have hc := all_range (k := 608) (all_range ok i.val i.isLt) k hk
  constructor
  · exact contains_positive (RegularMoment.left_contains hn hk hm hb i hc)
      (RegularMoment.left_nonneg hm (point_nonneg _) (point_lt hk))
  · exact contains_positive (RegularMoment.right_contains hn hk hm hb i hc)
      (RegularMoment.right_nonneg hm (point_nonneg _) (point_lt hk))
  · intro ha v hv
    exact contains_positive (RegularMoment.cut_contains hn hk hb i hc ha hv)
      (K_pos hm i ((point_nonneg _).trans_lt hv.1)).le

theorem entrance_moments (hn : n ≤ 55) (hm : ∀ i, 0 < m i)
    (hb : ∀ j : Fin n, bm[j.val]!.Contains (m j)) (ok : rowsOK n bm = true) :
    RegularEntrance.Moments m (fun i k => ((rows n bm)[i]!)[k]!.x)
      (fun i k => ((rows n bm)[i]!)[k]!.y) := by
  constructor <;> intro i k hk <;> rw [rows_get, vec_get _ hk]
  · exact (moment_ok hn hm hb ok i k hk).lo
  · exact (moment_ok hn hm hb ok i k hk).hi

def pairValue (A B : Triple) : Box := A.x * B.x + A.y * B.y + A.z * B.z

lemma vec_valid {f : ℕ → Triple} (h : (prepare f).ok = true) {k : ℕ} (hk : k < 608) :
    (f k).valid = true := by
  apply Array.all_eq_true'.mp (show (vec f).all Triple.valid = true from h)
  exact Array.mem_map.mpr ⟨k, by simpa [vGrid] using hk, rfl⟩

lemma product_contains {f g : ℕ → Triple} {p : ℕ → ℝ}
    (hf : (prepare f).ok = true) (hg : (prepare g).ok = true)
    (h : ∀ k < 608, (pairValue (f k) (g k)).Contains (p k)) :
    (product (prepare f) (prepare g)).Contains (∑ k ∈ Finset.range 608, p k) := by
  apply Box.dot_spec (vec_size f) (vec_size g) hf hg
  intro k hk
  rw [vec_get _ hk, vec_get _ hk]
  exact h k hk

end WeightedHilbert.RegularGrid
