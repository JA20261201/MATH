"""Check all named axiom reports in a fresh per-module replay."""
from collections import Counter
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
wanted = {f'OACutChallenge.{x}' for x in ('partial_two', 'full_two', 'partial_three', 'full_three')}
wanted.update({'OAGeneralCuts.surviving_count_bound', 'HighDistanceSpectrum.exact_spectrum', 'HighDistanceSpectrum.exact_spectrum_shadow_one', 'OAGeneralCuts.surviving_count_shadow_one', 'OAGeneralCuts.surviving_count_shadow_multiple', 'OAGeneralCuts.surviving_count_list_shadow', 'OAGeneralCuts.visibility_sum_eq', 'ListShadowSpectrum.exact_spectrum_multiple', 'ListShadowSpectrum.exact_spectrum_list', 'ListShadowSpectrum.exact_spectrum_fixed_alphabet', 'ListShadowSpectrum.exact_spectrum_refined_list', 'LongWalkSpectrum.exact_spectrum_averaged', 'LongWalkSpectrum.optimal_energy_off_zero', 'OAGeneralCuts.long_join_bound_central', 'LowCongruenceWitness.exists_rank_eight_energy_forty'})
wanted.update({'SymmetryEnergy.full_rank_of_orbit_energy','OASupportRank.convolution_support_rank','MatchedFullOALimitation.exists_matched_full_flat_loss_one','MatchedManyOALimitation.exists_matched_full_flat_loss_j','CompositeMatchedWitness.exists_rank_eight_energy_thirteen','CompositeMatchedWitness.exists_rank_eight_energy_457','OAGeneralCuts.centerPruned_no_path','OAGeneralCuts.splitCuts_bound','OASpectrumMatrix.no_two_walk_rank_lower_after_deletion'})
wanted.update({'LongWalkSpectrum.exact_spectrum_medium','LongWalkSpectrum.optimal_energy_off_zero_medium_conditioned','LongWalkSpectrum.exact_spectrum_medium_conditioned_strict','OAGeneralCuts.exists_zero_medium_charge_conditioned','MatchedLayerWitness.exists_matched_rank_eight_energy_two'})
wanted.update({'FourierMatchedWitness.exists_one', 'FourierMatchedWitness.exists_two'})
wanted.update({'GeneralEnergyLower.rank_add_energy', 'MatchedEnergyExact.matched_one_exact', 'MatchedEnergyExact.matched_two_exact'})
wanted.update({'IntermediateFixedWitness.exists_intermediate_d16', 'IntermediateFixedFourierWitness.exists_intermediate_seven', 'IntermediateFixedFourierWitness.actual_rank16_exact'})
wanted.update({'OASignedCover.signed_diagonal_full', 'OASignedCover.rank_add_cover', 'OASignedCover.tight_cover_matching', 'OASignedCover.ternary_saturated_cut'})
wanted.update({'OACanonicalCover.actual_allSix', 'OACanonicalCover.exists_certificate', 'OACanonicalCover.grid_certificate'})
wanted.update({'FourierThirdWitness.actual_cp_three', 'FourierThirdWitness.energy_three', 'FourierThirdWitness.exists_three'})
wanted.update({'OA9Third.ReverseCut.reverse_cut_full', 'OA9Third.ReverseCut.reverse_cut_divisibility',
    'OAActualReverse.actual_reverse_cut', 'OAActualReverse.matched_grid_reverse_coprime',
    'OAActualReverse.matched_grid_certificate_with_reverse', 'OA9Third.TensorCleanGraph.actual_graph',
    'OA9Third.GraphCoefficient.norm_bounds', 'OA9Third.TensorCleanGraph.actual_fiber_complex',
    'OAPairDimension.from_three_units', 'OAPairDimension.dimension_rational',
    'OA9Third.CertificateGraph.certificate_rules_out_prolongation',
    'OA9Third.GraphContradiction.no_large_reverse', 'OA9Third.GraphContradiction.reverse_norm_large'})
wanted.update({'OACanonicalThirdObstruction.no_six_from_grid',
    'OACanonicalThirdObstruction.matched_third_cost', 'OACanonicalThirdObstruction.valuation_third_cost',
    'OA9PairGraphStack.concrete_dimension', 'OA9PairGraphStack.graph_equation',
    'OAActualReverse.certificate_reverse_norm_gap', 'OACanonicalGraphReverse.actual_graph_reverse',
    'OACanonicalPairGraphIndex.forbidden_iff_not_good', 'OACanonicalActualCoefficients.graph_pairCoeff',
    'OACanonicalActualCoefficients.pairCoeff_at'})
wanted.update({'OAThirdRelabel.cp_relabel','OAThirdRelabel.ols3_matched_cost','OAThirdRelabel.ols3_valuation_cost'})
wanted.update({'OA11Universal.matched_cost_four_upper', 'OA11Universal.specialized_grid', 'OA11Energy5.grid', 'OA11Energy5.normalized_six_products'})
wanted.update({'OAMatchedFourBridge.exact_matched_cost','OAMatchedFourBridge.transfer_cost_of_dvd','OAMatchedFourBridge.dividing_cost_four_attained','OAMatchedFourBridge.dividing_precision_exact_four'})
standard = {'propext', 'Classical.choice', 'Quot.sound'}
logdir = Path(sys.argv[1])
total = 0
for source in sorted((ROOT / 'current').glob('*.lean')):
    expected = re.findall(r'^\s*#print axioms\s+([A-Za-z0-9_.]+)', source.read_text(), re.M)
    log = (logdir / (source.stem + '.log')).read_text()
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    remaining = list(reports)
    for goal in expected:
        matches = [i for i, (name, _) in enumerate(remaining) if name == goal or name.endswith('.' + goal)]
        if len(matches) != 1:
            raise SystemExit(f'{source.stem}: missing or ambiguous report for {goal}')
        name, axioms = remaining.pop(matches[0])
        extra = {x.strip() for x in axioms.split(',') if x.strip()} - standard
        if extra:
            raise SystemExit(f'{name}: non-standard axiom {extra}')
        wanted.discard(name)
        total += 1
    if remaining:
        raise SystemExit(f'{source.stem}: unexpected reports {remaining}')
if wanted:
    raise SystemExit(f'Missing flagship reports: {sorted(wanted)}')
print(f'All {total} expected named axiom reports checked; original exact minima, list-shadow and long-join spectra, visibility identity and weak-modulus witness found.')
