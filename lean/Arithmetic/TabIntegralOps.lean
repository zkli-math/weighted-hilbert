/-!
# Natural number operations in Appendix D.3

Mesh points are right endpoints in units of 2⁻⁴³, with the first
left endpoint supplied separately. Heights and stopping weights have
units 2⁻⁹⁰. The mass of a step is rounded up in units 2⁻⁴² and the
average kernel on the step is rounded up in units 2⁻³².
-/
namespace WeightedHilbert.Tab.IntCheck

def V : Nat := 2^43
def N : Nat := 2^90
def H : Nat := 2^42
def B : Nat := 2^32
def U : Nat := 10^13
def start : Nat := 2^21
def stop : Nat := 2^76
def tailA : Nat := 925005511265580249429
def overhead : Nat := 282677714645739869

def ceilDiv (n d : Nat) : Nat := (n+d-1)/d

def meshOK : Nat → List Nat → Bool
  | l, [] => decide (l = stop)
  | l, r::es => decide (l < r) && meshOK r es

def heightsOK : List Nat → List Nat → Bool
  | [], [] => true
  | _::es, h::hs => decide (0 < h) && heightsOK es hs
  | _, _ => false

def ordered : List Nat → List Nat → Bool
  | [], [] => true
  | h::hs, k::ks => decide (h ≤ k) && ordered hs ks
  | _, _ => false

def onMesh (f : Nat → Nat → Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | l, r::es => f l r :: onMesh f r es

def weights (es : List Nat) : List Nat :=
  onMesh (fun l r => ceilDiv (N*V*(r-l)) (l*r)) start es

def mass (l r h : Nat) : Nat := ceilDiv (h*(r-l)) (2^91)

def areas : Nat → List Nat → List Nat → List Nat
  | l, r::es, h::hs => mass l r h :: areas r es hs
  | _, _, _ => []

def area (es hs : List Nat) : List Nat := areas start es hs

def kpStep (n d l r : Nat) : Nat :=
  ceilDiv (B*(d*V)^2) ((d*V+n*l)*(d*V+n*r))

def kmStep (n d l r : Nat) : Nat :=
  if 2*n*r ≤ d*V then ceilDiv (B*(d*V)^2) ((d*V-n*l)*(d*V-n*r))
  else if 2*n*l ≤ d*V then ceilDiv (B*(d*V-2*n*l)*d*V) (n*(d*V-n*l)*(r-l))
  else 0

def kp (n d : Nat) (es : List Nat) : List Nat := onMesh (kpStep n d) start es
def km (n d : Nat) (es : List Nat) : List Nat := onMesh (kmStep n d) start es

def noCut (n d a b l r : Nat) : Bool :=
  decide (2*a*r ≤ b*V) ||
    (decide (d*V ≤ 2*n*r) && decide (2*a*l ≤ b*V)) ||
    decide (d*V ≤ 2*n*l)

def spanOK (n d a b : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | l, r::es => noCut n d a b l r && spanOK n d a b r es

end WeightedHilbert.Tab.IntCheck
