import Arithmetic.TabLayout
import Arithmetic.TabIntegralAData
import Arithmetic.TabIntegralJData

/-!
# Integral calculations for a whole table of profiles

The right endpoints of the partition are common to all rows. The
arrays of masses are computed once by cache. At each endpoint
the two arrays of average kernel bounds are shared by all rows.
-/
namespace WeightedHilbert.Tab
open IntCheck

structure Steps where
  mesh : List Nat
  K : Array (List Nat)
  L : Array (List Nat)
  deriving Inhabited, Repr

namespace Steps

def key (s : Steps) (i : Nat) := s.K[i]!
def low (s : Steps) (i : Nat) := s.L[i]!

def costs (mesh : List Nat) (rows : Array (List Nat)) : Array Int :=
  let w := weights mesh
  rows.map fun hs => (chargeUnits w hs : Int)

def A (s : Steps) : Array Int := costs s.mesh s.K
def C (s : Steps) : Array Int := costs s.mesh s.L

def pack (mesh : List Nat) (rows : Array (List Nat)) : Array (Array Nat) :=
  rows.map fun hs => (area mesh hs).toArray

def values (rev : Array Nat) (f g : Array (Array Nat)) (p m : Array Nat) : D4Values :=
  Array.ofFn fun i : Fin f.size =>
    let t := rev[i.val]!
    let j := dot f[i.val]! p
    ((overhead + (j + dot f[t]! m) : Nat), (overhead + (j + dot g[t]! m) : Nat))

structure Packed where
  mesh : List Nat
  f : Array (Array Nat)
  g : Array (Array Nat)

def cache (s : Steps) : Packed := ⟨s.mesh, pack s.mesh s.K, pack s.mesh s.L⟩

def Packed.J (c : Packed) (rev : Array Nat) (q : Rat) : D4Values :=
  values rev c.f c.g (kp q.num.toNat q.den c.mesh).toArray
    (km q.num.toNat q.den c.mesh).toArray

def J (s : Steps) (rev : Array Nat) : Rat → D4Values := s.cache.J rev

def rowCheck (s : Steps) (d : Layout) (i : Nat) : Bool :=
  decide (d.rev[i]! < d.rows.size) &&
    heightsOK s.mesh (s.key i) && heightsOK s.mesh (s.low i) &&
    ordered (s.low i) (s.key i) &&
    (!d.flat[i]! || s.key i == s.low i)

def check (s : Steps) (d : Layout) : Bool :=
  s.K.size == d.rows.size && s.L.size == d.rows.size &&
    d.rev.size == d.rows.size && d.flat.size == d.rows.size &&
    meshOK start s.mesh && (List.range d.rows.size).all (s.rowCheck d)

def spans (s : Steps) (Y : List Rat) : Bool :=
  (Y.zip Y.tail).all fun p =>
    spanOK p.1.num.toNat p.1.den p.2.num.toNat p.2.den start s.mesh

end Steps
end WeightedHilbert.Tab
