import Arithmetic.PencilInteger

/-!
# Four optional kernel computations at higher precision

The candidate integers are produced by checks/digits.py with 100 places
and 20 guard digits. The computation uses only the integers below.
-/
namespace WeightedHilbert.Pencil.Digits

def T : Int :=
  964494189494122098283393874513621143040183188012540215994594225508707497449963592702717126605035299921640169195568836735
def X : Int :=
  31581133491378037656915644462779165875058433949469487034125973901204150571396395545645739239021536452
def lo : Int := X*10^20
def hi : Int := (X+1)*10^20
def Q : Int := 10^120

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem left_lower : verify false (start 42 T lo Q multiple) 41 = true := by
  decide +kernel

theorem right_lower : verify false (start 43 T lo Q multiple) 42 = true := by
  decide +kernel

theorem left_upper : verify true (start 42 T hi Q multiple) 41 = true := by
  decide +kernel

theorem right_upper : verify true (start 43 T hi Q multiple) 42 = true := by
  decide +kernel

end WeightedHilbert.Pencil.Digits
