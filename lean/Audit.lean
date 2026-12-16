import WeightedHilbert

/-!
A read-only check of the final statements and their axiom dependencies.
This file is not an input to the proofs.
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
#print Paper.Cstar
#print Paper.admissibleConstants
#print Paper.sumOff
#print Paper.b
#print Paper.value
#print Paper.f
#check Paper.main
#check Paper.exact
#check Paper.isolation
#check Paper.digits
#check Paper.blocks
#check Paper.proportions
#check Paper.valley
#check Paper.fixed
#check Paper.quadratic
#check Paper.penalty
#check Paper.stability
#check Paper.phases
#check Paper.local_pairs
#check Paper.local_limit
#check Paper.nonnegative_truncation
#check Paper.near_pairs
#check Paper.nearby_limit
#check Paper.branches
#print Strings.InteriorLength
#print part
#print full
#print NoPeak
#print gaps
#print Inequality
#print spacing
#print answer
#print envelope
#print curve
#print model
#check Paper.finite_maximum
#check Rate.finite_lower
#check Rate.rate_of_checks
#print Paper.CN
#check Paper.rate
#check WeightedHilbert.main
#check WeightedHilbert.exact
#check sharp_iff
#check weighted_hilbert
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
#check Paper.finite_sieve
#check Paper.sieve_rate
#check sharp_insertion
#check Pair.maximum
#check isolated_answer
#check answer_hundred
#check answer_degree
#check parameter_degree
#check Crossing.parameter_mem_field
#check crossing_fields
#check resultant_associated
#check resultant_irreducible
#check resultant_degree
#check dirichlet
#check large_sieve
#check sieve_constant
#check periodic_constant
#check periodic_hilbert

#print axioms WeightedHilbert.Paper.main
#print axioms WeightedHilbert.Paper.exact
#print axioms WeightedHilbert.Paper.isolation
#print axioms WeightedHilbert.Paper.digits
#print axioms WeightedHilbert.Paper.blocks
#print axioms WeightedHilbert.Paper.proportions
#print axioms WeightedHilbert.Paper.valley
#print axioms WeightedHilbert.Paper.fixed
#print axioms WeightedHilbert.Paper.quadratic
#print axioms WeightedHilbert.Paper.penalty
#print axioms WeightedHilbert.Paper.stability
#print axioms WeightedHilbert.Paper.phases
#print axioms WeightedHilbert.Paper.local_pairs
#print axioms WeightedHilbert.Paper.local_limit
#print axioms WeightedHilbert.Paper.nonnegative_truncation
#print axioms WeightedHilbert.Paper.near_pairs
#print axioms WeightedHilbert.Paper.nearby_limit
#print axioms WeightedHilbert.Paper.branches
#print axioms WeightedHilbert.Paper.maximum_attained
#print axioms WeightedHilbert.two_vector_lower
#print axioms WeightedHilbert.example_7227
#print axioms WeightedHilbert.Rate.examples
#print axioms WeightedHilbert.Paper.finite_maximum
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
#print axioms WeightedHilbert.Paper.CN_eq
#print axioms WeightedHilbert.Paper.CN_mono
#print axioms WeightedHilbert.Paper.rate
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
#print axioms WeightedHilbert.Paper.finite_sieve
#print axioms WeightedHilbert.Paper.sieve_rate
#print axioms WeightedHilbert.Insertion.two_stages
#print axioms WeightedHilbert.Insertion.normalized_unique
#print axioms WeightedHilbert.works_10018_div_pi
#print axioms WeightedHilbert.answer_hundred
#print axioms WeightedHilbert.answer_degree
#print axioms WeightedHilbert.parameter_degree
#print axioms WeightedHilbert.Crossing.parameter_mem_field
#print axioms WeightedHilbert.crossing_fields
#print axioms WeightedHilbert.resultant_irreducible
#print axioms WeightedHilbert.resultant_degree
#print axioms WeightedHilbert.isolated_answer
#print axioms WeightedHilbert.answer_unique_root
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
#print axioms WeightedHilbert.Regular.verified
#print axioms WeightedHilbert.Tab.Data.verified
#print axioms WeightedHilbert.main
#print axioms WeightedHilbert.exact
#print axioms WeightedHilbert.sharp_iff
#print axioms WeightedHilbert.weighted_hilbert
#print axioms WeightedHilbert.sharp_insertion
#print axioms WeightedHilbert.dirichlet
#print axioms WeightedHilbert.large_sieve
#print axioms WeightedHilbert.sieve_constant
#print axioms WeightedHilbert.periodic_hilbert
#print axioms WeightedHilbert.periodic_constant

open Lean Elab Command in
run_cmd do
  let pureProofs := [``Paper.maximum_attained, ``phaseIdentity, ``siteLaw, ``backgroundLaw, ``insertion, ``example_7227, ``two_vector_lower,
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
    ``Paper.finite_sieve,
    ``Pair.maximum, ``Insertion.two_stages, ``Insertion.normalized_unique,
    ``minimax, ``algebraic_answer, ``works_10018_div_pi, ``explicit_counterexample,
    ``answer_hundred, ``answer_degree, ``parameter_degree, ``Crossing.parameter_mem_field,
    ``crossing_fields, ``resultant_associated, ``resultant_irreducible, ``resultant_degree,
     ``isolated_answer, ``answer_unique_root, ``optimal_of_checks,
    ``exact_of_checks, ``lengths_of_checks,
    ``nearby_of_checks, ``concentration_of_checks, ``valley_of_check, 
    ``blocks_of_checks, ``Extension.branches_of_checks, ``Profile.stability, ``Bearing.argumentLaw, ``Bearing.phases_of_checks,
    ``Bearing.Band.Local.Pricing.arbitrary_widths, ``Bearing.Band.Local.cross_of_checks, ``Bearing.Band.Local.estimate_of_checks, ``Bearing.Band.Local.tracking, ``Bearing.Band.Local.obstruction_of_checks, ``Bearing.Band.Local.sharp, ``Bearing.Band.Local.alternate_rate,
    ``Bearing.Band.nearPairs_of_checks, ``Bearing.Band.tracking_of_checks, ``Bearing.Band.Check.negative, ``Bearing.Band.prediction_digits, ``Bearing.Band.short_negative, ``Bearing.Band.full_limit, ``Gap.estimate, ``proportions_of_checks, ``eventually_better, 
    ``Rate.examples,
    ``Rate.finite_lower,
    ``Rate.finite_mono,
    ``FixedSize.maximum, ``FixedSize.strict, ``FixedSize.every_nonzero, ``Paper.finite_maximum,
    ``Rate.Product.product_identity,
    ``Rate.product_error_local,
    ``Rate.placement,
    ``Rate.packets,
    ``Rate.steps_of_packets,
    ``Rate.examples_of_steps,
    ``RateTravel.crossloss_blocks,
    ``Rate.finite_upper_of_checks,
    ``Rate.rate_of_checks,
    ``Paper.CN_eq,
    ``Paper.CN_mono,
    ``Mixture.derivative, ``Mixture.share_digits, ``Insertion.balanced_pair,
    ``Mixture.share_example, ``Mixture.quadratic_of_checks, ``Mixture.law, ``Mixture.fixed_of_checks, ``strict_nearby_of_checks]
  let evaluated := [``Paper.sieve_rate, ``Paper.main, ``Paper.rate, ``Paper.exact, ``Paper.isolation, ``Paper.digits,
    ``Paper.blocks, ``Paper.proportions, ``Paper.valley, ``Paper.branches, ``Paper.stability, ``Paper.phases, ``Paper.local_pairs, ``Paper.local_limit, ``Paper.nonnegative_truncation, ``Paper.near_pairs, ``Paper.nearby_limit, ``Paper.penalty, ``Paper.quadratic, ``Paper.fixed,
    ``Regular.verified, ``Tab.Data.verified, ``WeightedHilbert.main,
    ``WeightedHilbert.exact, ``weighted_hilbert, ``sharp, ``sharp_constant,
    ``sharp_iff, ``sharp_insertion, ``dirichlet, ``large_sieve, ``sieve_constant,
    ``periodic_hilbert, ``periodic_constant]
  let usual := [``propext, ``Classical.choice, ``Quot.sound]
  let compiler := [``Lean.ofReduceBool, ``Lean.trustCompiler]
  for t in pureProofs do
    let deps ← Lean.collectAxioms t
    unless deps.all (fun a => a ∈ usual) do
      throwError "Unexpected axiom in {t}: {deps}"
  for t in evaluated do
    let deps ← Lean.collectAxioms t
    unless deps.all (fun a => a ∈ usual ++ compiler) && compiler.all (fun a => a ∈ deps) do
      throwError "Unexpected axiom set in {t}: {deps}"
  logInfo "The kernel proofs and the proofs using compiler evaluation have the declared dependencies."

-- Check all local modules, including the parts that do not occur in the
-- final conclusions. The only excluded definitions are generated by
-- Lean as implementations of recursive functions for the compiler.
open Lean Elab Command in
run_cmd do
  let src ← getEnv
  let mut compiled := #[]
  let mut checked := 0
  let mut helpers := 0
  let mut mods := 0
  for n in src.header.moduleNames, m in src.header.moduleData do
    unless [`WeightedHilbert, `Verified, `Arithmetic].contains n.getRoot do continue
    mods := mods + 1
    for c in m.constants do
      if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
      if c.isUnsafe || c.isPartial then
        unless c.name.getString! == "_unsafe_rec" do
          throwError "Unexpected unsafe or partial definition {c.name}"
        helpers := helpers + 1
        continue
      checked := checked + 1
      for k in c.getUsedConstantsAsSet do
        if [`sorryAx, `Lean.ofReduceNat, `Lean.reduceNat, `Lean.trustCompiler].contains k then
          throwError "Unexpected reference in {c.name} to {k}"
        if [`Lean.ofReduceBool, `Lean.reduceBool].contains k then
          unless n == `Verified.Regular || n == `Verified.Ordinary do
            throwError "Unexpected compiled decision {c.name}"
          if k == `Lean.ofReduceBool then
            compiled := compiled.push n
            logInfo m!"{c.name} uses {k}"
  unless compiled.size == 2 && compiled.contains `Verified.Regular &&
      compiled.contains `Verified.Ordinary do
    throwError "Expected one evaluation in each of the two verification modules."
  logInfo m!"Inspected {checked} declarations in {mods} project modules."
  logInfo m!"Left out {helpers} generated _unsafe_rec helpers. No project axioms."

