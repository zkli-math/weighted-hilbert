import WeightedHilbert.ExampleCosts
import WeightedHilbert.ExampleStatement

/-!
# An explicit list of 7,227 points exceeding pi

No native evaluation is used here. To rebuild the input from the
coefficients in the article's ancillary files, see tools/make_example.py.
-/
namespace WeightedHilbert

theorem example_7227 : Example.Counter 7227 (by decide) :=
  Example.realize Example.details0 Example.result0 (by norm_num [Example.offset])

end WeightedHilbert
