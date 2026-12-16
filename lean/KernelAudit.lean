import WeightedHilbert.Core

/-!
This file can be checked before the two large native evaluations.
It is separate from the proof. None of its declarations is imported
by the main theorems.
-/

open WeightedHilbert
#check Bearing.argumentLaw
#check Bearing.phases_of_checks
#print Bearing.PhaseEstimate
#print Bearing.blockError
#print Bearing.target
#print Bearing.shift
#print axioms Bearing.argumentLaw
#print axioms Bearing.phases_of_checks
#print Bearing.Band.Local.Estimate
#print Bearing.Band.Local.Obstruction
#print Bearing.Band.Local.lengthLog
#check Bearing.Band.Local.Pricing.arbitrary_widths
#print axioms Bearing.Band.Local.Pricing.arbitrary_widths
#check Bearing.Band.Local.cross_of_checks
#print axioms Bearing.Band.Local.cross_of_checks
#check Bearing.Band.Local.estimate_of_checks
#print axioms Bearing.Band.Local.estimate_of_checks
#check Bearing.Band.Local.tracking
#print axioms Bearing.Band.Local.tracking
#check Bearing.Band.Local.obstruction_of_checks
#print axioms Bearing.Band.Local.obstruction_of_checks
#check Bearing.Band.Local.sharp
#print axioms Bearing.Band.Local.sharp
#check Bearing.Band.Local.alternate_rate
#print axioms Bearing.Band.Local.alternate_rate
#print Bearing.Band.term
#print Bearing.Band.partialSum
#print Bearing.Band.value
#print Bearing.Band.prediction
#print Bearing.Band.NearPairs
#check Bearing.Band.nearPairs_of_checks
#print axioms Bearing.Band.nearPairs_of_checks
#check Bearing.Band.tracking_of_checks
#print axioms Bearing.Band.tracking_of_checks
#check Bearing.Band.Check.negative
#print axioms Bearing.Band.Check.negative
#check Bearing.Band.prediction_digits
#print axioms Bearing.Band.prediction_digits
#check Bearing.Band.short_negative
#print axioms Bearing.Band.short_negative
#check Bearing.Band.full_limit
#print axioms Bearing.Band.full_limit
#check Exterior.price_far
#check Exterior.saving
#print axioms Exterior.price_far
#print axioms Exterior.saving
#print Inequality
#print spacing
#print answer
#print envelope
#print curve
#print model
#check FixedSize.closed_max
#check Rate.finite_lower
#check Rate.rate_of_checks
#check two_vector_lower
#check example_7227
#check answer_digits
#check elementary_bounds
#check explicit_counterexample
#check Insertion.two_stages
#check Insertion.normalized_unique
#check Sieve.primal_iff
#check Sieve.periodic_nearest
#print Sieve.Fixed.Primal
#print Sieve.Fixed.Periodic
#print Sieve.Fixed.best
#check Sieve.Fixed.primal_iff
#check Sieve.Fixed.best_primal
#check Sieve.Fixed.best_periodic
#check Sieve.Fixed.best_bounds
#check Sieve.Fixed.close
#check Sieve.Fixed.rate_of_checks
#check exact_of_checks
#check lengths_of_checks
#check blocks_of_checks
#check proportions_of_checks
#check Gap.estimate
#check Profile.stability
#check Extension.branches_of_checks
#check valley_of_check
#check eventually_better
#check Mixture.share_example
#check Mixture.fixed_of_checks
#check Mixture.law
#check Mixture.quadratic_of_checks

#print axioms WeightedHilbert.phaseIdentity
#print axioms WeightedHilbert.insertion
#print axioms WeightedHilbert.Pair.maximum
#print axioms WeightedHilbert.Sieve.primal_iff
#print axioms WeightedHilbert.Sieve.periodic_nearest
#print axioms WeightedHilbert.Sieve.both_iff
#print axioms WeightedHilbert.Sieve.Fixed.primal_iff
#print axioms WeightedHilbert.Sieve.Fixed.best_primal
#print axioms WeightedHilbert.Sieve.Fixed.best_periodic
#print axioms WeightedHilbert.Sieve.Fixed.best_bounds
#print axioms WeightedHilbert.Sieve.Fixed.close
#print axioms WeightedHilbert.Sieve.Fixed.rate_of_checks
#print axioms WeightedHilbert.Sieve.Lift.repeated
#print axioms WeightedHilbert.Sieve.Lift.project_H
#print axioms WeightedHilbert.Sieve.Lift.cost_bound
#print axioms WeightedHilbert.Insertion.two_stages
#print axioms WeightedHilbert.Insertion.normalized_unique
#print axioms WeightedHilbert.two_vector_lower
#print axioms WeightedHilbert.example_7227
#print axioms WeightedHilbert.Rate.examples
#print axioms WeightedHilbert.FixedSize.closed_max
#print axioms WeightedHilbert.Rate.finite_lower
#print axioms WeightedHilbert.Rate.finite_mono
#print axioms WeightedHilbert.Rate.Product.product_identity
#print axioms WeightedHilbert.Rate.product_error_local
#print axioms WeightedHilbert.Rate.placement
#print axioms WeightedHilbert.Rate.packets
#print axioms WeightedHilbert.Rate.steps_of_packets
#print axioms WeightedHilbert.Rate.examples_of_steps
#print axioms WeightedHilbert.RateTravel.crossloss_blocks
#print axioms WeightedHilbert.Rate.finite_upper_of_checks
#print axioms WeightedHilbert.Rate.rate_of_checks
#print axioms WeightedHilbert.minimax
#print axioms WeightedHilbert.algebraic_answer
#print axioms WeightedHilbert.works_10018_div_pi
#print axioms WeightedHilbert.explicit_counterexample
#print axioms WeightedHilbert.exact_of_checks
#print axioms WeightedHilbert.lengths_of_checks
#print axioms WeightedHilbert.nearby_of_checks
#print axioms WeightedHilbert.concentration_of_checks
#print axioms WeightedHilbert.valley_of_check
#print axioms WeightedHilbert.blocks_of_checks
#print axioms WeightedHilbert.proportions_of_checks
#print axioms WeightedHilbert.Gap.estimate
#print axioms WeightedHilbert.Profile.stability
#print axioms WeightedHilbert.Extension.branches_of_checks
#print axioms WeightedHilbert.eventually_better
#print axioms WeightedHilbert.Mixture.derivative
#print axioms WeightedHilbert.Mixture.share_digits
#print axioms WeightedHilbert.Insertion.balanced_pair
#print axioms WeightedHilbert.Mixture.share_example
#print axioms WeightedHilbert.Mixture.fixed_of_checks
#print axioms WeightedHilbert.Mixture.law
#print axioms WeightedHilbert.Mixture.quadratic_of_checks
#print axioms WeightedHilbert.strict_nearby_of_checks

open Lean Elab Command in
run_cmd do
  let targets := [``phaseIdentity, ``siteLaw, ``backgroundLaw, ``insertion,
    ``Sieve.primal_iff, ``Sieve.periodic_nearest, ``Sieve.periodic_iff, ``Sieve.both_iff,
    ``Sieve.coefficient_digits, ``Sieve.mean_iff,
    ``Sieve.Fixed.primal_iff,
    ``Sieve.Fixed.best_primal,
    ``Sieve.Fixed.best_periodic,
    ``Sieve.Fixed.best_bounds,
    ``Sieve.Fixed.close,
    ``Sieve.Fixed.rate_of_checks,
    ``Sieve.Lift.repeated,
    ``Sieve.Lift.project_H,
    ``Sieve.Lift.cost_bound,
    ``Pair.maximum, ``Insertion.two_stages, ``Insertion.normalized_unique,
    ``example_7227, ``two_vector_lower, ``minimax, ``algebraic_answer, ``works_10018_div_pi,
    ``explicit_counterexample, ``optimal_of_checks, ``exact_of_checks, ``lengths_of_checks,
    ``nearby_of_checks, ``concentration_of_checks, ``valley_of_check, 
    ``blocks_of_checks, ``Extension.branches_of_checks, ``Profile.stability, ``Bearing.argumentLaw, ``Bearing.phases_of_checks,
    ``Bearing.Band.Local.Pricing.arbitrary_widths, ``Bearing.Band.Local.cross_of_checks, ``Bearing.Band.Local.estimate_of_checks, ``Bearing.Band.Local.tracking, ``Bearing.Band.Local.obstruction_of_checks, ``Bearing.Band.Local.sharp, ``Bearing.Band.Local.alternate_rate,
    ``Bearing.Band.nearPairs_of_checks, ``Bearing.Band.tracking_of_checks, ``Bearing.Band.Check.negative, ``Bearing.Band.prediction_digits, ``Bearing.Band.short_negative, ``Bearing.Band.full_limit, ``Gap.estimate, ``proportions_of_checks, ``eventually_better, 
    ``Rate.examples,
    ``Rate.finite_lower,
    ``Rate.finite_mono,
    ``FixedSize.maximum, ``FixedSize.strict, ``FixedSize.every_nonzero, ``FixedSize.closed_max,
    ``Rate.Product.product_identity,
    ``Rate.product_error_local,
    ``Rate.placement,
    ``Rate.packets,
    ``Rate.steps_of_packets,
    ``Rate.examples_of_steps,
    ``RateTravel.crossloss_blocks,
    ``Rate.finite_upper_of_checks,
    ``Rate.rate_of_checks,
    ``Mixture.derivative, ``Mixture.share_digits, ``Insertion.balanced_pair,
    ``Mixture.share_example, ``Mixture.quadratic_of_checks, ``Mixture.law, ``Mixture.fixed_of_checks, ``strict_nearby_of_checks]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for t in targets do
    let deps ← Lean.collectAxioms t
    unless deps.all (fun a => a ∈ allowed) do
      throwError "Unexpected axiom in {t}: {deps}"
  logInfo "All selected implications and short bounds passed the kernel axiom audit."

