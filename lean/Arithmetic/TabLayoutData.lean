import Arithmetic.TabLineData
import Arithmetic.TabLayoutCheck

/-!
# Combined executable check for Appendix D.1–2
-/
namespace WeightedHilbert.Tab

def Layout.basicCheck (d : Layout) : Bool :=
  d.commonCheck &&
  (List.range 4).all (fun i => lineCheck d.X d.Z[i]!.toList) &&
  (List.range d.rows.size).all (fun i =>
    d.rowCheck i && lineCheck d.X d.rows[i]!.V.toList)

def d12Check (d : Layout) (J : D4Values) : Bool := d.basicCheck && d.listsCheck J

end WeightedHilbert.Tab
