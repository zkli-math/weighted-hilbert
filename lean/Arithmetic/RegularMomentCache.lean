import Arithmetic.RegularGridRowsData

/-!
# Shared evaluation of the regular moment rows

At each argument the three reciprocal-power sums use a single pass over
the sites. The two moments use the same central value, slope and
curvature range. The order of all fixed-point operations is preserved.
-/
namespace WeightedHilbert.RegularMoment
open Checked RegularGrid

private structure Sums where
  sq : Checked
  cube : Checked
  fourth : Checked

private def collect (f : Nat → Sums) : Nat → Sums
  | 0 => ⟨0,0,0⟩
  | k+1 =>
    let r := collect f k
    let t := f k
    ⟨r.sq+t.sq, r.cube+t.cube, r.fourth+t.fourth⟩

private theorem collect_eq (f : Nat → Sums) (n : Nat) :
    collect f n = ⟨total (fun j => (f j).sq) n, total (fun j => (f j).cube) n,
      total (fun j => (f j).fourth) n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [collect, ih, total, total, total]

private def pools (n : Nat) (bm : Array Box) (i s : Nat) (X : Box) : Sums :=
  collect (fun j =>
    if j < i ∨ i+s < j then
      let R := (wrap (Box.ofInt ((j:Int)-i)) - wrap X)⁻¹
      let M := wrap bm[j]!
      let R2 := R^2
      let R3 : Checked := ⟨R2.box * R.box, R.ok⟩
      let R4 : Checked := ⟨R3.box * R.box, R.ok⟩
      ⟨M*R2, M*R3, M*R4⟩
    else ⟨0,0,0⟩) n

private theorem pools_eq (n : Nat) (bm : Array Box) (i s : Nat) (X : Box) :
    pools n bm i s X = ⟨poolCalc n bm i s 2 X, poolCalc n bm i s 3 X, poolCalc n bm i s 4 X⟩ := by
  unfold pools poolCalc
  rw [collect_eq]
  congr 2 <;> funext j <;> split <;> rfl

private def evalCell (n : Nat) (bm : Array Box) (i k : Nat) : Box.Triple × Bool :=
  let Y := centerBox k
  let X := spanBox k
  let s := skip k
  let M := wrap bm[i]!
  let V := wrap Y
  let mid := pools n bm i s Y
  let full := pools n bm i s X
  let B := 1 + mid.sq
  let G := 2 * mid.cube
  let BX := 1 + full.sq
  let U := smoothCalc (near k) V M B
  let D := firstCalc (near k) V M B G
  let C := curvatureCalc (near k) (wrap X) M BX (2*full.cube) (6*full.fourth)
  let l := singularCalc (near k) false k + smoothMomentCalc false k U D C
  let r := singularCalc (near k) true k + smoothMomentCalc true k U D C
  let c := if edge k < 16 then 0 else smoothCalc false (wrap X) M BX
  (⟨positivePart l.box,positivePart r.box,positivePart c.box⟩,l.ok && r.ok && c.ok)

private theorem evalCell_eq (n : Nat) (bm : Array Box) (i k : Nat) :
    evalCell n bm i k = (momentVec n bm i k,cellOK n bm i k) := by
  unfold evalCell
  simp only [pools_eq]
  rfl

private def assemble {α β : Type} (A : Array α) (f : α → β × Bool) : Array β × Bool :=
  let entries := A.map f
  (entries.map Prod.fst, entries.all Prod.snd)

private theorem assemble_eq {α β : Type} (A : Array α) (f : α → β) (p : α → Bool) :
    assemble A (fun x => (f x,p x)) = (A.map f,A.all p) := by
  simp [assemble, Array.map_map, Function.comp_def]

private def row (n : Nat) (bm : Array Box) (i : Nat) : Array Box.Triple × Bool :=
  assemble vGrid (evalCell n bm i)

private theorem row_eq (n : Nat) (bm : Array Box) (i : Nat) :
    row n bm i = (vec (momentVec n bm i),vGrid.all (cellOK n bm i)) := by
  rw [row, show evalCell n bm i = _ from funext (evalCell_eq n bm i)]
  exact assemble_eq vGrid (momentVec n bm i) (cellOK n bm i)

def produce (n : Nat) (bm : Array Box) : Array (Array Box.Triple) × Bool :=
  assemble (Array.range n) (row n bm)

theorem produce_eq (n : Nat) (bm : Array Box) :
    produce n bm = (rows n bm, rowsOK n bm) := by
  rw [produce, show row n bm = _ from funext (row_eq n bm)]
  exact assemble_eq (Array.range n) (fun i => vec (momentVec n bm i))
    (fun i => vGrid.all (cellOK n bm i))

end WeightedHilbert.RegularMoment
