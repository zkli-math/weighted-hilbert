import WeightedHilbert.ExampleScore

/-!
# The short tests for an integer configuration

Use the ceiling of each summand of the weight. It is enough to check
the separation on adjacent pairs only.
-/

namespace WeightedHilbert.Example

def Site.re (p : Site) := (p.a : Int) - shift
def Site.im (p : Site) := (p.b : Int) - shift

def price (p : Site) : Int := - ((- (p.re^2 + p.im^2)) / (p.r : Int))

def within (p : Site) : Bool :=
  decide (0 < p.r ∧ p.a ≤ 2*shift ∧ p.b ≤ 2*shift)

def apart (p q : Site) : Bool :=
  decide (p.x + p.r ≤ q.x ∧ p.x + q.r ≤ q.x)

def headOK (p : Site) : List Site → Bool
  | [] => true
  | q::_ => apart p q

noncomputable section

def total (s : List Site) : Int :=
  List.rec 0 (fun p _ v => price p + v) s

def valid (s : List Site) : Bool :=
  List.rec true (fun p t v => within p && headOK p t && v) s

theorem valid_cons (p : Site) (L : List Site) :
    valid (p::L) = (within p && headOK p L && valid L) := rfl

theorem total_cons (p : Site) (L : List Site) :
    total (p::L) = price p + total L := rfl

end
end WeightedHilbert.Example
