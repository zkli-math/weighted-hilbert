import Arithmetic.RegularGridData

/-!
# Cached regular rows

Arrays of moment triples are shared by the entrance and derivative tests.
-/
namespace WeightedHilbert.RegularGrid

open Box (Triple)

def rows (n : Nat) (bm : Array Box) : Array (Array Triple) :=
  (Array.range n).map (fun i => vec (momentVec n bm i))

def rowsOK (n : Nat) (bm : Array Box) : Bool :=
  (Array.range n).all fun i => vGrid.all (RegularMoment.cellOK n bm i)

def fromArray (A : Array Triple) : Prepared := ⟨Box.pack A,A.all Triple.valid⟩
def cache (A : Array (Array Triple)) : Array Prepared := A.map fromArray

def allValid (A : Array Prepared) : Bool := A.all (·.ok)

structure Kernels where
  Jf : Prepared
  Jb : Prepared
  Ef : Prepared
  Eb : Prepared
  saving : Prepared
  deriving Inhabited

def vectors (l r : Rat) : Kernels :=
  ⟨prepare (outwardVec false l r), prepare (inwardVec false l r),
   prepare (outwardVec true l r), prepare (inwardVec true l r), prepare (saveVec true l r)⟩

def Kernels.ok (A : Kernels) : Bool :=
  A.Jf.ok && A.Jb.ok && A.Ef.ok && A.Eb.ok && A.saving.ok

def baseSaving : Prepared := prepare (saveVec false 0 1)
def unitShift : Prepared := prepare shiftVec

end WeightedHilbert.RegularGrid
