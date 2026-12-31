import Bogomolov.ArithAverageLimit
import Bogomolov.ArithCanonicalProjection
import Bogomolov.ArithFlat
import Bogomolov.ArithLineCircle
import Bogomolov.ArithLineCoefficients
import Bogomolov.ArithMixedLimit
import Bogomolov.ArithMomentCut
import Bogomolov.ArithOrientedTest
import Bogomolov.ArithSampleDiagonal
import Bogomolov.ArithSliceLimit
import Bogomolov.ArithToricBound
import Bogomolov.ArithVeronese
import Bogomolov.BiScaling
import Bogomolov.CanonicalApprox
import Bogomolov.CutAxes
import Bogomolov.CutDegree
import Bogomolov.CutTrace
import Bogomolov.Elliptic
import Bogomolov.FamilyHeight
import Bogomolov.GeoTanSelectFlag
import Bogomolov.MetricFamilyMixed
import Bogomolov.MetricGramTrace
import Bogomolov.MetricIndexKernel
import Bogomolov.MetricPowerExtension
import Bogomolov.MetricTwistedPoint
import Bogomolov.MomentCovariance
import Bogomolov.PointsDegree
import Bogomolov.PolynomialNull
import Bogomolov.ProjCharts
import Bogomolov.RegularAtlas
import Bogomolov.SpectralClass

/-- info: 'Bogomolov.arch_baseChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_baseChange

/-- info: 'Bogomolov.finite_baseChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finite_baseChange

/-- info: 'Bogomolov.mulHeight_baseChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mulHeight_baseChange

/-- info: 'Bogomolov.normalizedHeight_baseChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normalizedHeight_baseChange

/-- info: 'Bogomolov.homogeneous_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.homogeneous_certificate

/-- info: 'Bogomolov.sign_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sign_double

/-- info: 'Bogomolov.det_double_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.det_double_sum

/-- info: 'Bogomolov.det_product_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.det_product_expansion

/-- info: 'Bogomolov.det_product_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.det_product_integrable

/-- info: 'Bogomolov.det_product_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.det_product_integral

/-- info: 'Bogomolov.sample_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sample_conj

/-- info: 'Bogomolov.det_norm_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.det_norm_moments

/-- info: 'Bogomolov.det_norm_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.det_norm_lintegral

/-- info: 'Bogomolov.arithBlockTrace_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithBlockTrace_symm

/-- info: 'Bogomolov.arithSurfaceGram_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithSurfaceGram_add

/-- info: 'Bogomolov.arithAxisTrace_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithAxisTrace_padded

/-- info: 'Bogomolov.arithBlockTrace_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithBlockTrace_signed

/-- info: 'Bogomolov.arithSurfaceGram_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithSurfaceGram_signed

/-- info: 'Bogomolov.arithSurfaceGram_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithSurfaceGram_split

/-- info: 'Bogomolov.cutCard_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutCard_comm

/-- info: 'Bogomolov.cutLog_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutLog_comm

/-- info: 'Bogomolov.cutLog_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutLog_nonneg

/-- info: 'Bogomolov.cutLog_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutLog_pos

/-- info: 'Bogomolov.cutCard_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutCard_fin

/-- info: 'Bogomolov.cutCard_quot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutCard_quot

/-- info: 'Bogomolov.principal_card_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.principal_card_mul

/-- info: 'Bogomolov.cutCard_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutCard_mul

/-- info: 'Bogomolov.cutLog_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutLog_mul

/-- info: 'Bogomolov.cutCard_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutCard_one

/-- info: 'Bogomolov.cutLog_unit_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutLog_unit_mul

/-- info: 'Bogomolov.cutLog_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutLog_positive_iff

/-- info: 'Bogomolov.cutCard_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutCard_pow

/-- info: 'Bogomolov.cutCard_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutCard_prod

/-- info: 'Bogomolov.cutLog_prod_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutLog_prod_powers

/-- info: 'Bogomolov.cutLog_prod_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutLog_prod_primes

/-- info: 'Bogomolov.arith_power_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_power_increment

/-- info: 'Bogomolov.arith_shift_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_shift_increment

/-- info: 'Bogomolov.arith_flag_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_flag_step

/-- info: 'Bogomolov.arith_line_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_line_avoid

/-- info: 'Bogomolov.arith_finite_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_finite_avoid

/-- info: 'Bogomolov.arith_ideal_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_ideal_power

/-- info: 'Bogomolov.arith_filter_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_filter_regular

/-- info: 'Bogomolov.multiplier_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.multiplier_mem

/-- info: 'Bogomolov.multiplierMap_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.multiplierMap_range

/-- info: 'Bogomolov.FreeBlock.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.FreeBlock.injective

/-- info: 'Bogomolov.multiplierSpace_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.multiplierSpace_rank_le

/-- info: 'Bogomolov.FreeBlock.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.FreeBlock.rank

/-- info: 'Bogomolov.FreeBlock.relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.FreeBlock.relation

/-- info: 'Bogomolov.freeBlock_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.freeBlock_maximal

/-- info: 'Bogomolov.ComplexGauge.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.zero

/-- info: 'Bogomolov.ComplexGauge.det_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.det_mem

/-- info: 'Bogomolov.fibreLaplacian_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fibreLaplacian_apply

/-- info: 'Bogomolov.fibrePair_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fibrePair_energy

/-- info: 'Bogomolov.fibrePair_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fibrePair_symm

/-- info: 'Bogomolov.fibreLaplacian_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fibreLaplacian_sum

/-- info: 'Bogomolov.fibrePair_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fibrePair_nonpos

/-- info: 'Bogomolov.fibrePair_zero_on_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fibrePair_zero_on_edges

/-- info: 'Bogomolov.fibrePair_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fibrePair_zero_iff

/-- info: 'Bogomolov.logarithmicLoss_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.logarithmicLoss_step

/-- info: 'Bogomolov.splittingLoss_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.splittingLoss_div

/-- info: 'Bogomolov.arith_multiple_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_multiple_lower

/-- info: 'Bogomolov.arith_block_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_block_exists

/-- info: 'Bogomolov.arith_block_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_block_lower

/-- info: 'Bogomolov.arith_almost_superadditive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_almost_superadditive

/-- info: 'Bogomolov.arith_linear_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_linear_coeff

/-- info: 'Bogomolov.arith_diagonal_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_diagonal_coeff

/-- info: 'Bogomolov.ramp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ramp_zero

/-- info: 'Bogomolov.rampSlope_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rampSlope_mul

/-- info: 'Bogomolov.arith_interval_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_interval_integrable

/-- info: 'Bogomolov.rampSlope_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rampSlope_integrable

/-- info: 'Bogomolov.rampSlope_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rampSlope_integral

/-- info: 'Bogomolov.RadialMetric.pair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RadialMetric.pair_eq

/-- info: 'Bogomolov.RadialMetric.slope_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RadialMetric.slope_product

/-- info: 'Bogomolov.RadialMetric.slope_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RadialMetric.slope_integrable

/-- info: 'Bogomolov.RadialMetric.pair_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RadialMetric.pair_integral

/-- info: 'Bogomolov.RadialMetric.pair_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RadialMetric.pair_symm

/-- info: 'Bogomolov.RadialMetric.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RadialMetric.index

/-- info: 'Bogomolov.latticeResidue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticeResidue_eq

/-- info: 'Bogomolov.latticeResidue_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticeResidue_card

/-- info: 'Bogomolov.dyadic_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dyadic_label

/-- info: 'Bogomolov.dyadic_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dyadic_distinct

/-- info: 'Bogomolov.dyadic_lattice_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dyadic_lattice_count

/-- info: 'Bogomolov.arith_square_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_square_linear

/-- info: 'Bogomolov.arith_second_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_second_difference

/-- info: 'Bogomolov.arith_first_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_first_difference

/-- info: 'Bogomolov.arith_first_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_first_bound

/-- info: 'Bogomolov.arith_index_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_index_telescope

/-- info: 'Bogomolov.vanishAt_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanishAt_mem

/-- info: 'Bogomolov.vanishAt_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanishAt_rank

/-- info: 'Bogomolov.space_rank_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.space_rank_nonzero

/-- info: 'Bogomolov.hopf_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hopf_dimension

/-- info: 'Bogomolov.arith_layer_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_layer_count

/-- info: 'Bogomolov.diff_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Bogomolov.diff_zero

/-- info: 'Bogomolov.diff_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diff_succ

/-- info: 'Bogomolov.diff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diff_shift

/-- info: 'Bogomolov.diff_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diff_sub

/-- info: 'Bogomolov.Dies.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Dies.mono

/-- info: 'Bogomolov.Numerical.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Numerical.add

/-- info: 'Bogomolov.numerical_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.numerical_shift

/-- info: 'Bogomolov.numerical_of_difference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.numerical_of_difference

/-- info: 'Bogomolov.Numerical.dies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Numerical.dies

/-- info: 'Bogomolov.Numerical.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Numerical.degree

/-- info: 'Bogomolov.diff_not_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diff_not_neg

/-- info: 'Bogomolov.Numerical.degree_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Numerical.degree_pos

/-- info: 'Bogomolov.Numerical.dim_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Numerical.dim_mono

/-- info: 'Bogomolov.Numerical.dim_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Numerical.dim_cut

/-- info: 'Bogomolov.pencilSeries.pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilSeries.pad

/-- info: 'Bogomolov.pencilPolynomial.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilPolynomial.add

/-- info: 'Bogomolov.pencilPolynomial.of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilPolynomial.of_mem

/-- info: 'Bogomolov.pencilPolynomial.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilPolynomial.shift

/-- info: 'Bogomolov.pencilPolynomial.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilPolynomial.smul

/-- info: 'Bogomolov.pencilPolynomial.aeval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilPolynomial.aeval

/-- info: 'Bogomolov.pencil_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_clear

/-- info: 'Bogomolov.arithMean_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithMean_mul

/-- info: 'Bogomolov.arithMean_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithMean_shift

/-- info: 'Bogomolov.arithMean_const_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithMean_const_le

/-- info: 'Bogomolov.arith_staircase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_staircase

/-- info: 'Bogomolov.kernel_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.kernel_integral

/-- info: 'Bogomolov.rescaled_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rescaled_kernel

/-- info: 'Bogomolov.twoScale_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.twoScale_bound

/-- info: 'Bogomolov.twoScale_rescaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.twoScale_rescaled

/-- info: 'Bogomolov.spectral_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.spectral_identity

/-- info: 'Bogomolov.spectral_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.spectral_integrable

/-- info: 'Bogomolov.spectral_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.spectral_integral

/-- info: 'Bogomolov.essential_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.essential_lower

/-- info: 'Bogomolov.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.quadratic

/-- info: 'Bogomolov.test_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.test_gap

/-- info: 'Bogomolov.weighted_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weighted_gap

/-- info: 'Bogomolov.cancel_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cancel_large

/-- info: 'Bogomolov.heat_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.heat_scale

/-- info: 'Bogomolov.optimize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.optimize

/-- info: 'Bogomolov.degree_of_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.degree_of_obstruction

/-- info: 'Bogomolov.tube_to_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tube_to_height

/-- info: 'Bogomolov.improved_tube_to_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.improved_tube_to_height

/-- info: 'Bogomolov.conormal_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.conormal_product

/-- info: 'Bogomolov.character_radius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.character_radius_le

/-- info: 'Bogomolov.character_powers_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.character_powers_lt

/-- info: 'Bogomolov.quotient_representative_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.quotient_representative_small

/-- info: 'Bogomolov.coeffMass_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coeffMass_over

/-- info: 'Bogomolov.coeffMass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coeffMass_add

/-- info: 'Bogomolov.coeffMass_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coeffMass_smul

/-- info: 'Bogomolov.coeffMass_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coeffMass_zero

/-- info: 'Bogomolov.coeffMass_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coeffMass_monomial

/-- info: 'Bogomolov.coeffMass_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coeffMass_sum

/-- info: 'Bogomolov.coeffMass_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coeffMass_mul

/-- info: 'Bogomolov.coeffMass_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coeffMass_component

/-- info: 'Bogomolov.pencil_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_linear

/-- info: 'Bogomolov.off_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.off_pencil

/-- info: 'Bogomolov.off_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.off_quadratic

/-- info: 'Bogomolov.off_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.off_cross

/-- info: 'Bogomolov.step_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.step_bound

/-- info: 'Bogomolov.tate_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tate_limit

/-- info: 'Bogomolov.tate_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tate_error

/-- info: 'Bogomolov.tate_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tate_nonnegative

/-- info: 'Bogomolov.tate_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tate_parallelogram

/-- info: 'Bogomolov.tate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tate_zero

/-- info: 'Bogomolov.tate_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tate_nsmul

/-- info: 'Bogomolov.FamilyBalance.sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.FamilyBalance.sums

/-- info: 'Bogomolov.FamilyBalance.natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.FamilyBalance.natural

/-- info: 'Bogomolov.FamilyBalance.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.FamilyBalance.integral

/-- info: 'Bogomolov.vector_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vector_denominator

/-- info: 'Bogomolov.vector_denominator_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vector_denominator_sum

/-- info: 'Bogomolov.FamilyBalance.rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.FamilyBalance.rational

/-- info: 'Bogomolov.Frequency.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Frequency.add

/-- info: 'Bogomolov.Frequency.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Frequency.sub

/-- info: 'Bogomolov.Trig.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.const

/-- info: 'Bogomolov.Trig.periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.periodic

/-- info: 'Bogomolov.Trig.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.smooth

/-- info: 'Bogomolov.Trig.diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.diff

/-- info: 'Bogomolov.Trig.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.bounded

/-- info: 'Bogomolov.Trig.mul_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.mul_mode

/-- info: 'Bogomolov.Trig.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.mul

/-- info: 'Bogomolov.direction_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.direction_wave

/-- info: 'Bogomolov.direction_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.direction_add

/-- info: 'Bogomolov.direction_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.direction_scale

/-- info: 'Bogomolov.Trig.direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.direction

/-- info: 'Bogomolov.Trig.integrable_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.integrable_comp

/-- info: 'Bogomolov.field_formally_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.field_formally_smooth

/-- info: 'Bogomolov.differential_base_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.differential_base_injective

/-- info: 'Bogomolov.differential_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.differential_injective

/-- info: 'Bogomolov.differential_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.differential_nonzero

/-- info: 'Bogomolov.geo_translate_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_translate_constant

/-- info: 'Bogomolov.geo_translate_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_translate_average

/-- info: 'Bogomolov.geo_word_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_word_weight

/-- info: 'Bogomolov.geo_word_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_word_expansion

/-- info: 'Bogomolov.geo_jet_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_jet_expansion

/-- info: 'Bogomolov.geo_jet_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_jet_mem

/-- info: 'Bogomolov.geo_integer_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_integer_tsum

/-- info: 'Bogomolov.geo_integral_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_integral_series

/-- info: 'Bogomolov.GeoIntegerDensity.tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoIntegerDensity.tsum

/-- info: 'Bogomolov.geoSquareTrace_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSquareTrace_sum

/-- info: 'Bogomolov.geoSquareTrace_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSquareTrace_nonneg

/-- info: 'Bogomolov.geoSquareTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSquareTrace_zero

/-- info: 'Bogomolov.geo_trace_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_trace_adjoint

/-- info: 'Bogomolov.geo_adjoint_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_adjoint_mul

/-- info: 'Bogomolov.geo_trace_symm_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_trace_symm_adjoint

/-- info: 'Bogomolov.geo_trace_polarize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_trace_polarize

/-- info: 'Bogomolov.geo_trace_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_trace_difference

/-- info: 'Bogomolov.geo_trace_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_trace_identity

/-- info: 'Bogomolov.cell_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cell_exchange

/-- info: 'Bogomolov.ball_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ball_exchange

/-- info: 'Bogomolov.periodic_ball_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.periodic_ball_mean

/-- info: 'Bogomolov.cutoff_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutoff_smooth

/-- info: 'Bogomolov.cutoff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutoff_one

/-- info: 'Bogomolov.cutoff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutoff_zero

/-- info: 'Bogomolov.cutoff_deriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutoff_deriv_zero

/-- info: 'Bogomolov.cutoff_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutoff_antitone

/-- info: 'Bogomolov.radial_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.radial_deriv

/-- info: 'Bogomolov.radial_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.radial_continuous

/-- info: 'Bogomolov.rate_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rate_continuous

/-- info: 'Bogomolov.field_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.field_smooth

/-- info: 'Bogomolov.field_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.field_derivative

/-- info: 'Bogomolov.rate_le_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rate_le_divergence

/-- info: 'Bogomolov.absHeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_nonneg

/-- info: 'Bogomolov.absHeight_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_coe

/-- info: 'Bogomolov.absHeight_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_pow

/-- info: 'Bogomolov.absHeight_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_tensor

/-- info: 'Bogomolov.common_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.common_field

/-- info: 'Bogomolov.absHeight_segre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_segre

/-- info: 'Bogomolov.absHeight_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_smul

/-- info: 'Bogomolov.absHeight_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_linear

/-- info: 'Bogomolov.homogeneousComponent_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.homogeneousComponent_mul_right

/-- info: 'Bogomolov.homogeneous_colon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.homogeneous_colon

/-- info: 'Bogomolov.piece_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.piece_cut

/-- info: 'Bogomolov.piece_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.piece_inter

/-- info: 'Bogomolov.hilbert_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_cut

/-- info: 'Bogomolov.hilbert_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_antitone

/-- info: 'Bogomolov.hilbert_pos_of_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_pos_of_form

/-- info: 'Bogomolov.gaussWeight_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussWeight_integral

/-- info: 'Bogomolov.gaussWeight_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussWeight_integrable

/-- info: 'Bogomolov.gaussWeight_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussWeight_mass

/-- info: 'Bogomolov.gaussWeight_secant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussWeight_secant

/-- info: 'Bogomolov.gaussWeight_int_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussWeight_int_sq

/-- info: 'Bogomolov.gaussWeight_secant_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussWeight_secant_integral

/-- info: 'Bogomolov.gaussWeight_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussWeight_sq

/-- info: 'Bogomolov.free_reduction_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.free_reduction_card

/-- info: 'Bogomolov.free_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.free_regular

/-- info: 'Bogomolov.cutCard_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutCard_base

/-- info: 'Bogomolov.cutLog_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutLog_base

/-- info: 'Bogomolov.cutLog_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutLog_int

/-- info: 'Bogomolov.cut_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cut_factor

/-- info: 'Bogomolov.MultiplicativeSeries.of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MultiplicativeSeries.of_le

/-- info: 'Bogomolov.arith_block_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_block_denominator

/-- info: 'Bogomolov.arith_block_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_block_map

/-- info: 'Bogomolov.freeBlock_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.freeBlock_count

/-- info: 'Bogomolov.ComplexGauge.sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.sum_le

/-- info: 'Bogomolov.ComplexGauge.dist_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.dist_le

/-- info: 'Bogomolov.ComplexGauge.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.upper

/-- info: 'Bogomolov.ComplexGauge.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.continuous

/-- info: 'Bogomolov.ComplexGauge.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.lower

/-- info: 'Bogomolov.ComplexGauge.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.compact

/-- info: 'Bogomolov.augmentedFibre_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.augmentedFibre_apply

/-- info: 'Bogomolov.augmentedFibre_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.augmentedFibre_sum

/-- info: 'Bogomolov.augmentedFibre_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.augmentedFibre_injective

/-- info: 'Bogomolov.fibreCorrection_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fibreCorrection_spec

/-- info: 'Bogomolov.fibreCorrection_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fibreCorrection_unique

/-- info: 'Bogomolov.fibrePair_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fibrePair_sub

/-- info: 'Bogomolov.correctedSquare_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.correctedSquare_identity

/-- info: 'Bogomolov.correctedSquare_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.correctedSquare_maximal

/-- info: 'Bogomolov.ramp_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ramp_derivative

/-- info: 'Bogomolov.RadialMetric.derivative_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RadialMetric.derivative_ae

/-- info: 'Bogomolov.RadialMetric.dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RadialMetric.dirichlet

/-- info: 'Bogomolov.RadialMetric.index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RadialMetric.index_eq

/-- info: 'Bogomolov.arith_count_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_count_lt

/-- info: 'Bogomolov.arith_knot_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_knot_split

/-- info: 'Bogomolov.toricRoof_min_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricRoof_min_sorted

/-- info: 'Bogomolov.toricRoof_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricRoof_sorted

/-- info: 'Bogomolov.arith_knot_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_knot_count

/-- info: 'Bogomolov.arith_max_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_max_sum

/-- info: 'Bogomolov.toricRoof_sum_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricRoof_sum_sorted

/-- info: 'Bogomolov.toricRoof_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricRoof_sum

/-- info: 'Bogomolov.lattice_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lattice_representative

/-- info: 'Bogomolov.lattice_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lattice_difference

/-- info: 'Bogomolov.lattice_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lattice_count

/-- info: 'Bogomolov.arith_diff_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_diff_congr

/-- info: 'Bogomolov.arith_diff_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_diff_add

/-- info: 'Bogomolov.arith_diff_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_diff_scale

/-- info: 'Bogomolov.arith_diff_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_diff_product

/-- info: 'Bogomolov.arith_diff_dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_diff_dilate

/-- info: 'Bogomolov.arith_leading_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_leading_unique

/-- info: 'Bogomolov.concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.concentration

/-- info: 'Bogomolov.tube_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tube_small

/-- info: 'Bogomolov.lower_from_heat_and_tubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lower_from_heat_and_tubes

/-- info: 'Bogomolov.second_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.second_product

/-- info: 'Bogomolov.pencil_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_zero

/-- info: 'Bogomolov.pencil_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_neg

/-- info: 'Bogomolov.pencil_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_opposite

/-- info: 'Bogomolov.pencil_newton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_newton

/-- info: 'Bogomolov.cross_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cross_trace

/-- info: 'Bogomolov.volumeCross_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.volumeCross_formula

/-- info: 'Bogomolov.volumeCross_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.volumeCross_off

/-- info: 'Bogomolov.volumeCross_diag_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.volumeCross_diag_off

/-- info: 'Bogomolov.pencil_root_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_root_first

/-- info: 'Bogomolov.pencil_root_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_root_second

/-- info: 'Bogomolov.volumeCross_eq_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.volumeCross_eq_root

/-- info: 'Bogomolov.originHeight_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.originHeight_limit

/-- info: 'Bogomolov.originHeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.originHeight_nonneg

/-- info: 'Bogomolov.originHeight_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.originHeight_nsmul

/-- info: 'Bogomolov.originHeight_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.originHeight_parallelogram

/-- info: 'Bogomolov.real_relation_of_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.real_relation_of_dual

/-- info: 'Bogomolov.rational_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rational_test

/-- info: 'Bogomolov.functional_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.functional_descend

/-- info: 'Bogomolov.functional_on_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.functional_on_family

/-- info: 'Bogomolov.FamilyBalance.functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.FamilyBalance.functional

/-- info: 'Bogomolov.descend_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.descend_periodic

/-- info: 'Bogomolov.angular_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.angular_eval

/-- info: 'Bogomolov.angular_frequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.angular_frequency

/-- info: 'Bogomolov.wave_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.wave_separates

/-- info: 'Bogomolov.torus_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.torus_compact

/-- info: 'Bogomolov.periodic_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.periodic_approx

/-- info: 'Bogomolov.geo_formally_smooth_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_formally_smooth_of_injective

/-- info: 'Bogomolov.geo_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_lift

/-- info: 'Bogomolov.jetResidue_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jetResidue_surjective

/-- info: 'Bogomolov.jetResidue_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jetResidue_nilpotent

/-- info: 'Bogomolov.geo_jet_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_jet_lift

/-- info: 'Bogomolov.geo_jet_bigO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_jet_bigO

/-- info: 'Bogomolov.geo_jet_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_jet_schwarz

/-- info: 'Bogomolov.GeoIntegerDensity.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoIntegerDensity.congr

/-- info: 'Bogomolov.GeoSignedPush.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoSignedPush.congr

/-- info: 'Bogomolov.GeoSignedPush.iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoSignedPush.iUnion

/-- info: 'Bogomolov.GeoSignedPush.of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoSignedPush.of_regular

/-- info: 'Bogomolov.GeoIntegerDensity.constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoIntegerDensity.constant

/-- info: 'Bogomolov.geo_trace_scale_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_trace_scale_difference

/-- info: 'Bogomolov.GeoAmbientTrace.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAmbientTrace.linear

/-- info: 'Bogomolov.GeoWeightedTrace.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoWeightedTrace.linear

/-- info: 'Bogomolov.geo_transport_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_transport_error

/-- info: 'Bogomolov.geo_transport_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_transport_mono

/-- info: 'Bogomolov.geo_simultaneous_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_simultaneous_transport

/-- info: 'Bogomolov.absHeight_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_select

/-- info: 'Bogomolov.absHeight_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_outer

/-- info: 'Bogomolov.absHeight_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_sign

/-- info: 'Bogomolov.minors_height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.minors_height_le

/-- info: 'Bogomolov.minors_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.minors_change

/-- info: 'Bogomolov.minors_change_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.minors_change_height

/-- info: 'Bogomolov.grassHeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grassHeight_nonneg

/-- info: 'Bogomolov.grassHeight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grassHeight_eq

/-- info: 'Bogomolov.basis_from_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.basis_from_span

/-- info: 'Bogomolov.grassHeight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grassHeight_bound

/-- info: 'Bogomolov.scalarHeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarHeight_nonneg

/-- info: 'Bogomolov.scalarHeight_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarHeight_coe

/-- info: 'Bogomolov.scalarHeight_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarHeight_mul

/-- info: 'Bogomolov.scalarHeight_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarHeight_add

/-- info: 'Bogomolov.scalarHeight_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarHeight_pow

/-- info: 'Bogomolov.scalarHeight_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarHeight_neg

/-- info: 'Bogomolov.absHeight_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_le_sum

/-- info: 'Bogomolov.scalarHeight_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarHeight_eval

/-- info: 'Bogomolov.infinite_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.infinite_small

/-- info: 'Bogomolov.exists_small_eval_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.exists_small_eval_ne

/-- info: 'Bogomolov.biStage_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biStage_add

/-- info: 'Bogomolov.biStage_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biStage_variable

/-- info: 'Bogomolov.biStage_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biStage_nsmul

/-- info: 'Bogomolov.biStage_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biStage_monomial

/-- info: 'Bogomolov.biPiece_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biPiece_pow

/-- info: 'Bogomolov.biPiece_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biPiece_eq

/-- info: 'Bogomolov.biPiece_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biPiece_finite

/-- info: 'Bogomolov.hilbert_numerical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_numerical

/-- info: 'Bogomolov.hilbert_dim_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_dim_lt

/-- info: 'Bogomolov.productWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.productWeight_pos

/-- info: 'Bogomolov.productWeight_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.productWeight_continuous

/-- info: 'Bogomolov.productWeight_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.productWeight_norm

/-- info: 'Bogomolov.productWeight_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.productWeight_mass

/-- info: 'Bogomolov.productWeight_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.productWeight_integrable

/-- info: 'Bogomolov.productWeight_lmass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.productWeight_lmass

/-- info: 'Bogomolov.weightPair_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weightPair_int

/-- info: 'Bogomolov.weightPair_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weightPair_diag

/-- info: 'Bogomolov.weightPair_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weightPair_other

/-- info: 'Bogomolov.weightPair_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weightPair_off

/-- info: 'Bogomolov.weightPair_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weightPair_product

/-- info: 'Bogomolov.weightPair_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weightPair_integrable

/-- info: 'Bogomolov.weightPair_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weightPair_integral

/-- info: 'Bogomolov.ComplexGauge.compact_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.compact_det

/-- info: 'Bogomolov.ComplexGauge.det_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.det_le

/-- info: 'Bogomolov.ComplexGauge.unitDet_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.unitDet_exists

/-- info: 'Bogomolov.ComplexGauge.unitDet_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.unitDet_pos

/-- info: 'Bogomolov.ComplexGauge.logDet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.logDet_le

/-- info: 'Bogomolov.ArithmeticFibre.mult_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.mult_pos

/-- info: 'Bogomolov.ArithmeticFibre.mult_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.mult_ratio

/-- info: 'Bogomolov.ArithmeticFibre.weight_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.weight_symm

/-- info: 'Bogomolov.ArithmeticFibre.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.weight_nonneg

/-- info: 'Bogomolov.ArithmeticFibre.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.weight_pos

/-- info: 'Bogomolov.ArithmeticFibre.graph_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.graph_connected

/-- info: 'Bogomolov.ArithmeticFibre.degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.degree_eq

/-- info: 'Bogomolov.ArithmeticFibre.inter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.inter_eq

/-- info: 'Bogomolov.ArithmeticFibre.inter_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.inter_symm

/-- info: 'Bogomolov.ArithmeticFibre.inter_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.inter_component

/-- info: 'Bogomolov.ArithmeticFibre.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.distinct

/-- info: 'Bogomolov.ArithmeticFibre.total_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.total_degree

/-- info: 'Bogomolov.ArithmeticFibre.inter_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.inter_total

/-- info: 'Bogomolov.ArithmeticFibre.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.energy

/-- info: 'Bogomolov.ArithmeticFibre.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.index

/-- info: 'Bogomolov.ArithmeticFibre.equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.equality

/-- info: 'Bogomolov.ArithmeticFibre.inter_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.inter_add

/-- info: 'Bogomolov.ArithmeticFibre.inter_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.inter_smul

/-- info: 'Bogomolov.ArithmeticFibre.inter_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.inter_sub

/-- info: 'Bogomolov.ArithmeticFibre.inter_sub_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.inter_sub_square

/-- info: 'Bogomolov.ArithmeticFibre.shift_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.shift_total

/-- info: 'Bogomolov.ArithmeticFibre.eq_of_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.eq_of_table

/-- info: 'Bogomolov.ArithmeticFibre.table_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.table_index

/-- info: 'Bogomolov.toricWeight_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricWeight_change

/-- info: 'Bogomolov.toricSelf_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricSelf_pair

/-- info: 'Bogomolov.toricWeight_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricWeight_repeat

/-- info: 'Bogomolov.toricHilbert_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricHilbert_exact

/-- info: 'Bogomolov.toricRoof_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricRoof_attained

/-- info: 'Bogomolov.toricMonomial_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricMonomial_log

/-- info: 'Bogomolov.toricHilbert_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricHilbert_norm

/-- info: 'Bogomolov.arith_pos_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_pos_descend

/-- info: 'Bogomolov.arith_shift_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_shift_bound

/-- info: 'Bogomolov.arith_limsup_dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_limsup_dilate

/-- info: 'Bogomolov.arith_residual_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_residual_step

/-- info: 'Bogomolov.arith_residual_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_residual_sum

/-- info: 'Bogomolov.arith_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_residual_bound

/-- info: 'Bogomolov.arith_eventual_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_eventual_leading

/-- info: 'Bogomolov.arith_surface_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_surface_coeff

/-- info: 'Bogomolov.gaussian_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussian_second

/-- info: 'Bogomolov.gaussian_norm_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussian_norm_integral

/-- info: 'Bogomolov.displacement_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.displacement_sq

/-- info: 'Bogomolov.displacement_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.displacement_integrable

/-- info: 'Bogomolov.displacement_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.displacement_moment

/-- info: 'Bogomolov.diffuse_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diffuse_measurable

/-- info: 'Bogomolov.diffuse_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diffuse_probability

/-- info: 'Bogomolov.diffuse_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diffuse_concentration

/-- info: 'Bogomolov.mean_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mean_sq

/-- info: 'Bogomolov.covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.covariance

/-- info: 'Bogomolov.dense_preimage_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dense_preimage_iff

/-- info: 'Bogomolov.essential_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.essential_cover

/-- info: 'Bogomolov.incidence_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.incidence_bound

/-- info: 'Bogomolov.expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.expansion

/-- info: 'Bogomolov.periodic_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.periodic_tube

/-- info: 'Bogomolov.pencil_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_eval

/-- info: 'Bogomolov.complexVolume_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.complexVolume_zero

/-- info: 'Bogomolov.complexVolume_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.complexVolume_eval

/-- info: 'Bogomolov.realVolume_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.realVolume_eval

/-- info: 'Bogomolov.realVolume_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.realVolume_square

/-- info: 'Bogomolov.realVolume_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.realVolume_linear

/-- info: 'Bogomolov.realVolume_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.realVolume_cross

/-- info: 'Bogomolov.geo_signed_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_signed_injective

/-- info: 'Bogomolov.geo_signed_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_signed_near

/-- info: 'Bogomolov.arith_weighted_trace_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_weighted_trace_linear

/-- info: 'Bogomolov.arith_weighted_trace_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_weighted_trace_unique

/-- info: 'Bogomolov.polynomial_moment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.polynomial_moment_eq

/-- info: 'Bogomolov.eigen_multiset_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.eigen_multiset_of_moments

/-- info: 'Bogomolov.trace_symmetric_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.trace_symmetric_power

/-- info: 'Bogomolov.charpoly_of_power_traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.charpoly_of_power_traces

/-- info: 'Bogomolov.GeoAmbientTrace.power_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAmbientTrace.power_eq

/-- info: 'Bogomolov.simultaneous_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.simultaneous_charpoly

/-- info: 'Bogomolov.bound_eval₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bound_eval₂

/-- info: 'Bogomolov.bound_monic_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bound_monic_root

/-- info: 'Bogomolov.integral_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integral_height_bound

/-- info: 'Bogomolov.bi_component_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bi_component_mul

/-- info: 'Bogomolov.bi_colon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bi_colon

/-- info: 'Bogomolov.bi_kernel_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bi_kernel_cut

/-- info: 'Bogomolov.bi_kernel_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bi_kernel_inter

/-- info: 'Bogomolov.bi_hilbert_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bi_hilbert_cut

/-- info: 'Bogomolov.basic_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.basic_open

/-- info: 'Bogomolov.locus_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.locus_homogeneous

/-- info: 'Bogomolov.locus_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.locus_eval

/-- info: 'Bogomolov.locus_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.locus_antitone

/-- info: 'Bogomolov.locus_colon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.locus_colon

/-- info: 'Bogomolov.separate_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.separate_form

/-- info: 'Bogomolov.locus_hilbert_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.locus_hilbert_pos

/-- info: 'Bogomolov.projectiveDegree_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveDegree_pos

/-- info: 'Bogomolov.dimension_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dimension_mono

/-- info: 'Bogomolov.dimension_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dimension_strict

/-- info: 'Bogomolov.lineMoment_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineMoment_sum

/-- info: 'Bogomolov.lineMoment_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineMoment_int

/-- info: 'Bogomolov.lineMoment_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineMoment_integral

/-- info: 'Bogomolov.hermPair_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermPair_self

/-- info: 'Bogomolov.hermPair_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermPair_star

/-- info: 'Bogomolov.arith_sum_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_sum_components

/-- info: 'Bogomolov.rowUnit_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rowUnit_norm

/-- info: 'Bogomolov.arith_component_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_component_expansion

/-- info: 'Bogomolov.arith_choose_real_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_choose_real_rows

/-- info: 'Bogomolov.arith_component_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_component_pair

/-- info: 'Bogomolov.arith_gauge_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_gauge_average

/-- info: 'Bogomolov.ArithmeticFibre.horizontal_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.horizontal_mass

/-- info: 'Bogomolov.ArithmeticFibre.horizontal_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.horizontal_reduction

/-- info: 'Bogomolov.ArithmeticFibre.correction_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.correction_spec

/-- info: 'Bogomolov.ArithmeticFibre.correction_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.correction_unique

/-- info: 'Bogomolov.ArithmeticFibre.self_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.self_identity

/-- info: 'Bogomolov.ArithmeticFibre.self_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.self_maximal

/-- info: 'Bogomolov.ArithmeticFibre.orthogonal_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.orthogonal_lift

/-- info: 'Bogomolov.arith_monomial_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_monomial_leading

/-- info: 'Bogomolov.arith_leading_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_leading_sandwich

/-- info: 'Bogomolov.arith_numerical_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_numerical_asymptotic

/-- info: 'Bogomolov.normal_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normal_abs

/-- info: 'Bogomolov.gaussian_abs_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussian_abs_inner

/-- info: 'Bogomolov.gaussian_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussian_cos

/-- info: 'Bogomolov.gaussian_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussian_sin

/-- info: 'Bogomolov.gaussian_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaussian_score

/-- info: 'Bogomolov.tate_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tate_pullback

/-- info: 'Bogomolov.tate_eq_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tate_eq_of_bounded

/-- info: 'Bogomolov.tate_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tate_torsion

/-- info: 'Bogomolov.essential_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.essential_division

/-- info: 'Bogomolov.primitive_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.primitive_correction

/-- info: 'Bogomolov.primitive_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.primitive_limit

/-- info: 'Bogomolov.signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signs

/-- info: 'Bogomolov.conormal_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.conormal_test

/-- info: 'Bogomolov.planeBall_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.planeBall_pos

/-- info: 'Bogomolov.planeBall_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.planeBall_ratio

/-- info: 'Bogomolov.tube_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tube_mass

/-- info: 'Bogomolov.periodic_tube_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.periodic_tube_volume

/-- info: 'Bogomolov.geo_signed_push_noncritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_signed_push_noncritical

/-- info: 'Bogomolov.geo_signed_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_signed_push

/-- info: 'Bogomolov.quotient_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.quotient_point

/-- info: 'Bogomolov.lift_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lift_eval

/-- info: 'Bogomolov.small_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.small_lift

/-- info: 'Bogomolov.affine_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.affine_bounded

/-- info: 'Bogomolov.grid_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grid_shift

/-- info: 'Bogomolov.gridDiff_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridDiff_succ

/-- info: 'Bogomolov.gridDies.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridDies.mono

/-- info: 'Bogomolov.gridNumerical.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridNumerical.add

/-- info: 'Bogomolov.gridNumerical_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridNumerical_shift

/-- info: 'Bogomolov.gridNumerical_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridNumerical_diff

/-- info: 'Bogomolov.biPiece_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biPiece_missing

/-- info: 'Bogomolov.biHilbert_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biHilbert_empty

/-- info: 'Bogomolov.biHilbert_numerical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biHilbert_numerical

/-- info: 'Bogomolov.arith_cut_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_cut_diff

/-- info: 'Bogomolov.gradedSaturation_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gradedSaturation_step

/-- info: 'Bogomolov.GradedSaturation.pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GradedSaturation.pieces

/-- info: 'Bogomolov.arith_hypersurface_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_hypersurface_degree

/-- info: 'Bogomolov.hermPair_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermPair_add

/-- info: 'Bogomolov.hermPair_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermPair_smul

/-- info: 'Bogomolov.hermPair_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermPair_add_left

/-- info: 'Bogomolov.hermPair_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermPair_smul_left

/-- info: 'Bogomolov.chartRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chartRadius_pos

/-- info: 'Bogomolov.chartRadius_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chartRadius_sq

/-- info: 'Bogomolov.radius_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.radius_pair

/-- info: 'Bogomolov.radius_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.radius_complex

/-- info: 'Bogomolov.hermStretch_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermStretch_apply

/-- info: 'Bogomolov.stretch_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.stretch_pair

/-- info: 'Bogomolov.grow_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grow_pair

/-- info: 'Bogomolov.shrink_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shrink_pair

/-- info: 'Bogomolov.stretch_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.stretch_cancel

/-- info: 'Bogomolov.hermStretch_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermStretch_det

/-- info: 'Bogomolov.grow_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grow_det

/-- info: 'Bogomolov.conj_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.conj_radius

/-- info: 'Bogomolov.stretch_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.stretch_dot

/-- info: 'Bogomolov.stretch_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.stretch_norm

/-- info: 'Bogomolov.stretch_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.stretch_weight

/-- info: 'Bogomolov.archRow_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archRow_conjugate

/-- info: 'Bogomolov.ConjugateGauge.component_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConjugateGauge.component_bound

/-- info: 'Bogomolov.archBasisMatrix_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archBasisMatrix_apply

/-- info: 'Bogomolov.ConjugateGauge.block_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConjugateGauge.block_rows

/-- info: 'Bogomolov.ConjugateGauge.real_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConjugateGauge.real_rows

/-- info: 'Bogomolov.ArithmeticFibre.component_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.component_dvd

/-- info: 'Bogomolov.ArithmeticFibre.proper_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.proper_flat

/-- info: 'Bogomolov.ArithmeticFibre.baseDegree_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.baseDegree_flat

/-- info: 'Bogomolov.ArithmeticFibre.mass_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.mass_flat

/-- info: 'Bogomolov.ArithmeticFibre.orthogonal_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithmeticFibre.orthogonal_flat

/-- info: 'Bogomolov.arith_div_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_div_ratio

/-- info: 'Bogomolov.arith_replicated_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_replicated_limit

/-- info: 'Bogomolov.blur_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blur_mode

/-- info: 'Bogomolov.blur_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blur_add

/-- info: 'Bogomolov.blur_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blur_scale

/-- info: 'Bogomolov.Trig.blur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.blur

/-- info: 'Bogomolov.blur_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blur_direction

/-- info: 'Bogomolov.direction_blur_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.direction_blur_score

/-- info: 'Bogomolov.score_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.score_constant

/-- info: 'Bogomolov.blur_direction_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blur_direction_bound

/-- info: 'Bogomolov.blur_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blur_bound

/-- info: 'Bogomolov.blur_thirds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blur_thirds

/-- info: 'Bogomolov.AdditionEquations.approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.AdditionEquations.approx

/-- info: 'Bogomolov.AdditionEquations.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.AdditionEquations.limit

/-- info: 'Bogomolov.AdditionEquations.parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.AdditionEquations.parallelogram

/-- info: 'Bogomolov.AdditionEquations.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.AdditionEquations.smul

/-- info: 'Bogomolov.AdditionEquations.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.AdditionEquations.nonneg

/-- info: 'Bogomolov.AdditionEquations.division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.AdditionEquations.division

/-- info: 'Bogomolov.component_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.component_bound

/-- info: 'Bogomolov.integrate_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integrate_component

/-- info: 'Bogomolov.sum_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sum_components

/-- info: 'Bogomolov.block_from_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.block_from_signs

/-- info: 'Bogomolov.primitive_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.primitive_signs

/-- info: 'Bogomolov.signed_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signed_square

/-- info: 'Bogomolov.constant_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.constant_average

/-- info: 'Bogomolov.vertical_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vertical_average

/-- info: 'Bogomolov.index_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.index_polynomial

/-- info: 'Bogomolov.constant_nef_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.constant_nef_bound

/-- info: 'Bogomolov.index_energy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.index_energy_nonneg

/-- info: 'Bogomolov.field_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.field_compact

/-- info: 'Bogomolov.radial_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.radial_integrable

/-- info: 'Bogomolov.radial_integral_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.radial_integral_deriv

/-- info: 'Bogomolov.Stationary.radial_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.radial_antitone

/-- info: 'Bogomolov.grid_commute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grid_commute

/-- info: 'Bogomolov.gridDiff_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridDiff_swap

/-- info: 'Bogomolov.gridDiff_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridDiff_congr

/-- info: 'Bogomolov.gridDiff_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridDiff_zero

/-- info: 'Bogomolov.mixedDiff_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_left

/-- info: 'Bogomolov.mixedDiff_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_right

/-- info: 'Bogomolov.mixedDiff_succ_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_succ_left

/-- info: 'Bogomolov.mixedDiff_succ_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_succ_right

/-- info: 'Bogomolov.gridOrder_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridOrder_exists

/-- info: 'Bogomolov.GridOrder.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.succ

/-- info: 'Bogomolov.GridOrder.left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.left

/-- info: 'Bogomolov.GridOrder.right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.right

/-- info: 'Bogomolov.grid_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grid_steps

/-- info: 'Bogomolov.grid_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grid_constant

/-- info: 'Bogomolov.GridOrder.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.top

/-- info: 'Bogomolov.grid_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grid_axis

/-- info: 'Bogomolov.all_large_forms_of_variable_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.all_large_forms_of_variable_powers

/-- info: 'Bogomolov.gradedSaturation_of_variable_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gradedSaturation_of_variable_powers

/-- info: 'Bogomolov.gradedSaturation_of_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gradedSaturation_of_generators

/-- info: 'Bogomolov.tilt_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tilt_det

/-- info: 'Bogomolov.tilt_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tilt_map

/-- info: 'Bogomolov.chartWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chartWeight_pos

/-- info: 'Bogomolov.chartMoment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chartMoment_eq

/-- info: 'Bogomolov.tilt_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tilt_integrable

/-- info: 'Bogomolov.chartMoment_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chartMoment_int

/-- info: 'Bogomolov.chartMoment_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chartMoment_integral

/-- info: 'Bogomolov.archCombination_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archCombination_continuous

/-- info: 'Bogomolov.arith_rational_rows_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_rational_rows_dense

/-- info: 'Bogomolov.ConjugateGauge.rational_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConjugateGauge.rational_rows

/-- info: 'Bogomolov.arith_integer_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_integer_matrix

/-- info: 'Bogomolov.arith_integer_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_integer_real

/-- info: 'Bogomolov.archCombination_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archCombination_scale

/-- info: 'Bogomolov.ConjugateGauge.integer_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConjugateGauge.integer_rows

/-- info: 'Bogomolov.axes_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.axes_basis

/-- info: 'Bogomolov.axes_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.axes_const

/-- info: 'Bogomolov.axes_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.axes_norm

/-- info: 'Bogomolov.energy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.energy_pos

/-- info: 'Bogomolov.width_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.width_pos

/-- info: 'Bogomolov.heat_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.heat_norm

/-- info: 'Bogomolov.thirds_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.thirds_norm

/-- info: 'Bogomolov.evolve_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.evolve_mode

/-- info: 'Bogomolov.Trig.evolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.evolve

/-- info: 'Bogomolov.evolve_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.evolve_zero

/-- info: 'Bogomolov.homogeneous_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.homogeneous_tensor

/-- info: 'Bogomolov.absHeight_eval_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_eval_le

/-- info: 'Bogomolov.absHeight_eval_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_eval_ge

/-- info: 'Bogomolov.AdditionEquations.absApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.AdditionEquations.absApprox

/-- info: 'Bogomolov.PrimitiveApprox.nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PrimitiveApprox.nonpos

/-- info: 'Bogomolov.test_from_incidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.test_from_incidence

/-- info: 'Bogomolov.conditional_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.conditional_estimate

/-- info: 'Bogomolov.SectionPairing.deg_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionPairing.deg_nonneg

/-- info: 'Bogomolov.SectionPairing.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionPairing.nonnegative

/-- info: 'Bogomolov.SectionPairing.outer_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionPairing.outer_sym

/-- info: 'Bogomolov.SectionPairing.outer_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionPairing.outer_swap

/-- info: 'Bogomolov.SectionPairing.square_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionPairing.square_product

/-- info: 'Bogomolov.SectionPairing.square_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionPairing.square_degree

/-- info: 'Bogomolov.SectionPairing.outer_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionPairing.outer_complete

/-- info: 'Bogomolov.SectionPairing.square_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionPairing.square_index

/-- info: 'Bogomolov.metricBilinear_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBilinear_generator

/-- info: 'Bogomolov.metricTrilinear_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTrilinear_generator

/-- info: 'Bogomolov.metricTrilinear_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTrilinear_symm

/-- info: 'Bogomolov.metricTrilinear_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTrilinear_swap

/-- info: 'Bogomolov.metricErase_horiz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricErase_horiz

/-- info: 'Bogomolov.metricErase_vert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricErase_vert

/-- info: 'Bogomolov.metricForget_horiz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricForget_horiz

/-- info: 'Bogomolov.metricForget_vert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricForget_vert

/-- info: 'Bogomolov.metric_horizontal_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_horizontal_restriction

/-- info: 'Bogomolov.metricBilinear_vertical_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBilinear_vertical_zero

/-- info: 'Bogomolov.mixed_ratio_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixed_ratio_step

/-- info: 'Bogomolov.mixed_ratio_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixed_ratio_pow

/-- info: 'Bogomolov.mixed_polynomial_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixed_polynomial_bound

/-- info: 'Bogomolov.mixed_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixed_height_bound

/-- info: 'Bogomolov.Stationary.ball_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.ball_mono

/-- info: 'Bogomolov.Stationary.regular_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.regular_lower

/-- info: 'Bogomolov.Stationary.ball_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.ball_lower

/-- info: 'Bogomolov.geoPrimitive_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPrimitive_zero

/-- info: 'Bogomolov.geoPrimitive_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPrimitive_bounds

/-- info: 'Bogomolov.geoPrimitive_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPrimitive_deriv

/-- info: 'Bogomolov.geoPrimitive_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPrimitive_smooth

/-- info: 'Bogomolov.geoRadialPrimitive_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRadialPrimitive_smooth

/-- info: 'Bogomolov.geoRadialPrimitive_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRadialPrimitive_deriv

/-- info: 'Bogomolov.geoRadialPrimitive_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRadialPrimitive_compact

/-- info: 'Bogomolov.geoGradient_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGradient_smooth

/-- info: 'Bogomolov.geoGradient_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGradient_derivative

/-- info: 'Bogomolov.staircase_sum_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.staircase_sum_identity

/-- info: 'Bogomolov.gridLead_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridLead_succ

/-- info: 'Bogomolov.GridOrder.direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.direction

/-- info: 'Bogomolov.gridRay_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridRay_diff

/-- info: 'Bogomolov.gridRay_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridRay_tendsto

/-- info: 'Bogomolov.GridOrder.ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.ray

/-- info: 'Bogomolov.mixedDiff_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_add

/-- info: 'Bogomolov.mixedDiff_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_shift

/-- info: 'Bogomolov.grid_shift_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grid_shift_eventually

/-- info: 'Bogomolov.GridPositive.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridPositive.shift

/-- info: 'Bogomolov.GridPositive.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridPositive.add

/-- info: 'Bogomolov.gridPositive_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridPositive_zero

/-- info: 'Bogomolov.biHilbert_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biHilbert_nonneg

/-- info: 'Bogomolov.biHilbert_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biHilbert_positive

/-- info: 'Bogomolov.weighted_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weighted_pair

/-- info: 'Bogomolov.fsGram_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsGram_second

/-- info: 'Bogomolov.weight_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weight_det

/-- info: 'Bogomolov.chart_gram_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chart_gram_integral

/-- info: 'Bogomolov.fsDensity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsDensity_nonneg

/-- info: 'Bogomolov.arith_log_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_log_body

/-- info: 'Bogomolov.ConjugateGauge.integral_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConjugateGauge.integral_body

/-- info: 'Bogomolov.third_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.third_bound

/-- info: 'Bogomolov.hessian_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hessian_bound

/-- info: 'Bogomolov.third_derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.third_derivative_bound

/-- info: 'Bogomolov.closed_segre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.closed_segre

/-- info: 'Bogomolov.KummerPresentation.approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.approx

/-- info: 'Bogomolov.KummerPresentation.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.limit

/-- info: 'Bogomolov.KummerPresentation.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.nonneg

/-- info: 'Bogomolov.KummerPresentation.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.smul

/-- info: 'Bogomolov.KummerPresentation.parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.parallelogram

/-- info: 'Bogomolov.ratio_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ratio_pos

/-- info: 'Bogomolov.ratio_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ratio_power

/-- info: 'Bogomolov.ratio_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ratio_rescale

/-- info: 'Bogomolov.ratio_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ratio_lower

/-- info: 'Bogomolov.obstruction_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.obstruction_pos

/-- info: 'Bogomolov.obstruction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.obstruction_le

/-- info: 'Bogomolov.combine_obstructions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.combine_obstructions

/-- info: 'Bogomolov.analytic_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.analytic_reduction

/-- info: 'Bogomolov.product_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.product_height_bound

/-- info: 'Bogomolov.constant_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.constant_height_bound

/-- info: 'Bogomolov.square_test_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.square_test_cov

/-- info: 'Bogomolov.asymptotic_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.asymptotic_isometry

/-- info: 'Bogomolov.density_chart_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.density_chart_bounds

/-- info: 'Bogomolov.density_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.density_of_chart

/-- info: 'Bogomolov.geoDiv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDiv_smul

/-- info: 'Bogomolov.geoDiv_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDiv_gradient

/-- info: 'Bogomolov.geo_subsolution_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_subsolution_field

/-- info: 'Bogomolov.geo_subsolution_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_subsolution_rate

/-- info: 'Bogomolov.gridPolynomial_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridPolynomial_eval

/-- info: 'Bogomolov.gridPolynomial_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridPolynomial_coeff

/-- info: 'Bogomolov.mixedLead_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedLead_vanish

/-- info: 'Bogomolov.GridOrder.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.lower

/-- info: 'Bogomolov.gridOrder_of_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridOrder_of_rays

/-- info: 'Bogomolov.biSpace_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_add

/-- info: 'Bogomolov.biSpace_mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_mul_mem

/-- info: 'Bogomolov.biSpace_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_finite

/-- info: 'Bogomolov.biSpace_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_unit

/-- info: 'Bogomolov.biSpaceRank_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpaceRank_flip

/-- info: 'Bogomolov.arith_finite_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_finite_generators

/-- info: 'Bogomolov.seriesIdeal_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesIdeal_homogeneous

/-- info: 'Bogomolov.seriesIdeal_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesIdeal_vanish

/-- info: 'Bogomolov.seriesMap_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMap_left

/-- info: 'Bogomolov.seriesMap_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMap_right

/-- info: 'Bogomolov.seriesMap_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMap_piece

/-- info: 'Bogomolov.seriesMap_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMap_kernel

/-- info: 'Bogomolov.seriesMap_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMap_hilbert

/-- info: 'Bogomolov.biSpaceRank_properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpaceRank_properties

/-- info: 'Bogomolov.locus_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.locus_prime

/-- info: 'Bogomolov.closed_locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.closed_locus

/-- info: 'Bogomolov.dense_absHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dense_absHeight

/-- info: 'Bogomolov.KummerPresentation.dense_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.dense_canonical

/-- info: 'Bogomolov.tubeTest_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tubeTest_bound

/-- info: 'Bogomolov.tubeTest_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tubeTest_measurable

/-- info: 'Bogomolov.tubeTest_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tubeTest_integral

/-- info: 'Bogomolov.tubeTest_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tubeTest_periodic

/-- info: 'Bogomolov.heatAverage_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.heatAverage_test

/-- info: 'Bogomolov.cellAverage_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cellAverage_test

/-- info: 'Bogomolov.stationary_test_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.stationary_test_gap

/-- info: 'Bogomolov.areaFactor_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.areaFactor_continuous

/-- info: 'Bogomolov.areaFactor_at_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.areaFactor_at_isometry

/-- info: 'Bogomolov.graph_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.graph_distance

/-- info: 'Bogomolov.regular_of_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.regular_of_graph

/-- info: 'Bogomolov.geo_weight_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_weight_finite

/-- info: 'Bogomolov.geo_weighted_radial_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_weighted_radial_deriv

/-- info: 'Bogomolov.Stationary.weighted_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.weighted_rate

/-- info: 'Bogomolov.biPiece_gridY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biPiece_gridY

/-- info: 'Bogomolov.biSpace_gridY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_gridY

/-- info: 'Bogomolov.biSpace_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_mul_right

/-- info: 'Bogomolov.seriesMap_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMap_divisor

/-- info: 'Bogomolov.seriesMap_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMap_pencil

/-- info: 'Bogomolov.exists_regular_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.exists_regular_pencil

/-- info: 'Bogomolov.PolarizedModel.dim_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.dim_lt

/-- info: 'Bogomolov.PolarizedModel.degree_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.degree_pos

/-- info: 'Bogomolov.PolarizedModel.ratio_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.ratio_pos

/-- info: 'Bogomolov.PolarizedModel.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.minimum

/-- info: 'Bogomolov.PolarizedModel.delta_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.delta_le

/-- info: 'Bogomolov.PolarizedModel.delta_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.delta_attained

/-- info: 'Bogomolov.PolarizedModel.delta_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.delta_pos

/-- info: 'Bogomolov.eval_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.eval_substitute

/-- info: 'Bogomolov.regular_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.regular_continuous

/-- info: 'Bogomolov.veronese_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.veronese_ne

/-- info: 'Bogomolov.dual_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dual_veronese

/-- info: 'Bogomolov.span_dense_evaluations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.span_dense_evaluations

/-- info: 'Bogomolov.KummerPresentation.quartic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.quartic

/-- info: 'Bogomolov.KummerPresentation.double_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.double_continuous

/-- info: 'Bogomolov.distanceTest_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.distanceTest_bound

/-- info: 'Bogomolov.distanceTest_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.distanceTest_continuous

/-- info: 'Bogomolov.distanceTest_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.distanceTest_periodic

/-- info: 'Bogomolov.distanceTest_le_tubeTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.distanceTest_le_tubeTest

/-- info: 'Bogomolov.distanceTest_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.distanceTest_cell

/-- info: 'Bogomolov.distanceTest_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.distanceTest_heat

/-- info: 'Bogomolov.cell_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cell_finite

/-- info: 'Bogomolov.cell_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cell_add

/-- info: 'Bogomolov.cell_wave_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cell_wave_zero

/-- info: 'Bogomolov.pathMean_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pathMean_zero

/-- info: 'Bogomolov.pathMean_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pathMean_add

/-- info: 'Bogomolov.pathMean_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pathMean_scale

/-- info: 'Bogomolov.pathMean_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pathMean_mode

/-- info: 'Bogomolov.pathMean_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pathMean_limit

/-- info: 'Bogomolov.geoArea_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoArea_reference

/-- info: 'Bogomolov.geoArea_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoArea_volume

/-- info: 'Bogomolov.geoArea_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoArea_apply

/-- info: 'Bogomolov.geoArea_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoArea_isometry

/-- info: 'Bogomolov.geoArea_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoArea_plane

/-- info: 'Bogomolov.geoArea_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoArea_lipschitz

/-- info: 'Bogomolov.geoArea_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoArea_compare

/-- info: 'Bogomolov.geo_exponential_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_exponential_antitone

/-- info: 'Bogomolov.Stationary.weighted_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.weighted_antitone

/-- info: 'Bogomolov.geo_weighted_small_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_weighted_small_ball

/-- info: 'Bogomolov.Stationary.weighted_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.weighted_lower

/-- info: 'Bogomolov.biSpace_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_mul_pow

/-- info: 'Bogomolov.PencilRegular.iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PencilRegular.iterate

/-- info: 'Bogomolov.PencilRegular.leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PencilRegular.leading

/-- info: 'Bogomolov.PencilRegular.lead_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PencilRegular.lead_eval

/-- info: 'Bogomolov.thresholds_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.thresholds_nonempty

/-- info: 'Bogomolov.threshold_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.threshold_nonneg

/-- info: 'Bogomolov.minimumHeight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.minimumHeight_le

/-- info: 'Bogomolov.minimumHeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.minimumHeight_nonneg

/-- info: 'Bogomolov.degree_corollary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.degree_corollary

/-- info: 'Bogomolov.obstruction_iff_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.obstruction_iff_each

/-- info: 'Bogomolov.relativeDegree_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.relativeDegree_scale

/-- info: 'Bogomolov.obstruction_reduce_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.obstruction_reduce_integral

/-- info: 'Bogomolov.effective_iff_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.effective_iff_dense

/-- info: 'Bogomolov.chart_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chart_continuous

/-- info: 'Bogomolov.segre_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.segre_fst

/-- info: 'Bogomolov.segre_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.segre_snd

/-- info: 'Bogomolov.segre_slice_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.segre_slice_first

/-- info: 'Bogomolov.segre_slice_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.segre_slice_second

/-- info: 'Bogomolov.irreducible_image₂' does not depend on any axioms -/
#guard_msgs in
#print axioms Bogomolov.irreducible_image₂

/-- info: 'Bogomolov.KummerPresentation.sum_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.sum_diff

/-- info: 'Bogomolov.KummerPresentation.translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.translate

/-- info: 'Bogomolov.KummerPresentation.irreducible_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.irreducible_add

/-- info: 'Bogomolov.KummerPresentation.irreducible_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.irreducible_diff

/-- info: 'Bogomolov.homogeneousEval_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.homogeneousEval_scale

/-- info: 'Bogomolov.homogeneousEval_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.homogeneousEval_map

/-- info: 'Bogomolov.homogeneousEval_of_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.homogeneousEval_of_poly

/-- info: 'Bogomolov.QuarticLift.map_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.map_comp

/-- info: 'Bogomolov.QuarticLift.step_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.step_map

/-- info: 'Bogomolov.QuarticLift.step_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.step_scale

/-- info: 'Bogomolov.QuarticLift.step_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.step_nonzero

/-- info: 'Bogomolov.QuarticLift.certified_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.certified_scale

/-- info: 'Bogomolov.QuarticLift.certified_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.certified_map_iff

/-- info: 'Bogomolov.QuarticLift.iterate_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.iterate_map

/-- info: 'Bogomolov.QuarticLift.iterate_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.iterate_scale

/-- info: 'Bogomolov.QuarticLift.valid_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.valid_map_iff

/-- info: 'Bogomolov.QuarticLift.valid_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.valid_scale

/-- info: 'Bogomolov.QuarticLift.valid_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.valid_step

/-- info: 'Bogomolov.QuarticLift.valid_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.valid_iterate

/-- info: 'Bogomolov.QuarticLift.orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.orbit

/-- info: 'Bogomolov.QuarticLift.valid_of_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.valid_of_represents

/-- info: 'Bogomolov.KummerPresentation.quartic_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.quartic_lift

/-- info: 'Bogomolov.Trig.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.sum

/-- info: 'Bogomolov.Trig.hess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.hess

/-- info: 'Bogomolov.Trig.generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.generator

/-- info: 'Bogomolov.hess_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hess_add

/-- info: 'Bogomolov.hess_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hess_scale

/-- info: 'Bogomolov.generator_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.generator_add

/-- info: 'Bogomolov.generator_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.generator_scale

/-- info: 'Bogomolov.hess_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hess_mode

/-- info: 'Bogomolov.generator_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.generator_mode

/-- info: 'Bogomolov.pathMean_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pathMean_initial

/-- info: 'Bogomolov.pathMean_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pathMean_derivative

/-- info: 'Bogomolov.geoJacobian_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoJacobian_continuous

/-- info: 'Bogomolov.geoJacobian_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoJacobian_nonneg

/-- info: 'Bogomolov.geoJacobian_comp_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoJacobian_comp_isometry

/-- info: 'Bogomolov.geo_factor_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_factor_linear

/-- info: 'Bogomolov.geoJacobian_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoJacobian_pos

/-- info: 'Bogomolov.geoArea_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoArea_linear

/-- info: 'Bogomolov.geo_enlarge_to_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_enlarge_to_ball

/-- info: 'Bogomolov.geo_small_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_small_cover

/-- info: 'Bogomolov.PencilRegular.transcendental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PencilRegular.transcendental

/-- info: 'Bogomolov.pencilGen_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilGen_eval

/-- info: 'Bogomolov.pencilGen_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilGen_fraction

/-- info: 'Bogomolov.pencilGen_transcendental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilGen_transcendental

/-- info: 'Bogomolov.log_factorial_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.log_factorial_bound

/-- info: 'Bogomolov.evaluation_rank_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.evaluation_rank_pos

/-- info: 'Bogomolov.evaluation_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.evaluation_rank_le

/-- info: 'Bogomolov.hilbertMean_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbertMean_nonneg

/-- info: 'Bogomolov.hilbertMean_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbertMean_dense

/-- info: 'Bogomolov.KummerPresentation.hilbert_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.hilbert_bound

/-- info: 'Bogomolov.PolarizedModel.fundamental_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.fundamental_upper

/-- info: 'Bogomolov.model_noetherian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.model_noetherian

/-- info: 'Bogomolov.PolarizedModel.translate_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.translate_cover

/-- info: 'Bogomolov.PolarizedModel.quadratic_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.quadratic_nonpos

/-- info: 'Bogomolov.diff_zero_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Bogomolov.diff_zero_mem

/-- info: 'Bogomolov.sums_increasing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Bogomolov.sums_increasing

/-- info: 'Bogomolov.sums_zero_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Bogomolov.sums_zero_mem

/-- info: 'Bogomolov.sums_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sums_irreducible

/-- info: 'Bogomolov.sums_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sums_stable

/-- info: 'Bogomolov.sums_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sums_dense

/-- info: 'Bogomolov.sums_representation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sums_representation

/-- info: 'Bogomolov.tensorForm_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tensorForm_hom

/-- info: 'Bogomolov.eval_tensorForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.eval_tensorForm

/-- info: 'Bogomolov.vChart_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vChart_eval

/-- info: 'Bogomolov.veronese_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.veronese_const

/-- info: 'Bogomolov.veronese_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.veronese_scalar

/-- info: 'Bogomolov.veronese_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.veronese_preimage

/-- info: 'Bogomolov.closed_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.closed_veronese

/-- info: 'Bogomolov.topology_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.topology_veronese

/-- info: 'Bogomolov.separates_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.separates_veronese

/-- info: 'Bogomolov.coordNorm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordNorm_nonneg

/-- info: 'Bogomolov.coordNorm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordNorm_pos

/-- info: 'Bogomolov.coordNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordNorm_le

/-- info: 'Bogomolov.coordNorm_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordNorm_scale

/-- info: 'Bogomolov.coordLog_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordLog_scale

/-- info: 'Bogomolov.coordNorm_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordNorm_power

/-- info: 'Bogomolov.coordNorm_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordNorm_veronese

/-- info: 'Bogomolov.coordLog_segre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordLog_segre

/-- info: 'Bogomolov.coordNorm_eval_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordNorm_eval_bound

/-- info: 'Bogomolov.coordNorm_eval_ultra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordNorm_eval_ultra

/-- info: 'Bogomolov.QuarticLift.factor_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.factor_ge

/-- info: 'Bogomolov.QuarticLift.local_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.local_bounds

/-- info: 'Bogomolov.QuarticLift.good_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.good_step

/-- info: 'Bogomolov.QuarticLift.log_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.log_error

/-- info: 'Bogomolov.metric_monomial_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_monomial_factor

/-- info: 'Bogomolov.metric_veronese_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_veronese_action

/-- info: 'Bogomolov.projective_ratio_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projective_ratio_finite

/-- info: 'Bogomolov.projective_ratio_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projective_ratio_constant

/-- info: 'Bogomolov.projective_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projective_rigidity

/-- info: 'Bogomolov.projection_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projection_diag

/-- info: 'Bogomolov.projection_diag_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projection_diag_le

/-- info: 'Bogomolov.projection_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projection_bound

/-- info: 'Bogomolov.expand_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.expand_direction

/-- info: 'Bogomolov.column_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.column_divergence

/-- info: 'Bogomolov.tangent_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tangent_sq_bound

/-- info: 'Bogomolov.projection_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projection_integrable

/-- info: 'Bogomolov.projection_pair_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projection_pair_integrable

/-- info: 'Bogomolov.TorusStationary.column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusStationary.column

/-- info: 'Bogomolov.geo_distortion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_distortion

/-- info: 'Bogomolov.geo_areaFactor_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_areaFactor_continuousAt

/-- info: 'Bogomolov.geo_areaFactor_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_areaFactor_near

/-- info: 'Bogomolov.geoArea_local_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoArea_local_compare

/-- info: 'Bogomolov.scalarSpan_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarSpan_mem

/-- info: 'Bogomolov.scalarSpan_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarSpan_le

/-- info: 'Bogomolov.scalarSpan_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarSpan_mul

/-- info: 'Bogomolov.scalarSpan_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarSpan_one

/-- info: 'Bogomolov.scalarSpan_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarSpan_pow

/-- info: 'Bogomolov.scalarSpan_biSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarSpan_biSpace

/-- info: 'Bogomolov.scalarSpan_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarSpan_span

/-- info: 'Bogomolov.scalarSpan_fg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarSpan_fg

/-- info: 'Bogomolov.scalarSpan_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scalarSpan_map

/-- info: 'Bogomolov.minors_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.minors_nonzero

/-- info: 'Bogomolov.grass_coords_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grass_coords_ne

/-- info: 'Bogomolov.restrictForms_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.restrictForms_apply

/-- info: 'Bogomolov.restrict_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.restrict_range

/-- info: 'Bogomolov.restrict_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.restrict_ker

/-- info: 'Bogomolov.tensor_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tensor_ker

/-- info: 'Bogomolov.hilbert_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_rank

/-- info: 'Bogomolov.jet_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jet_fst

/-- info: 'Bogomolov.atRep_eq' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms Bogomolov.atRep_eq

/-- info: 'Bogomolov.JetSection.act_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.act_fst

/-- info: 'Bogomolov.JetSection.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.action

/-- info: 'Bogomolov.JetSection.act_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.act_const

/-- info: 'Bogomolov.JetSection.act_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.act_mul

/-- info: 'Bogomolov.JetSection.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.polynomial

/-- info: 'Bogomolov.JetSection.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.equation

/-- info: 'Bogomolov.JetSection.jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.jet

/-- info: 'Bogomolov.jet_section_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jet_section_exists

/-- info: 'Bogomolov.weight_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weight_blocks

/-- info: 'Bogomolov.ordered_multiset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ordered_multiset

/-- info: 'Bogomolov.ordered_bimonomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ordered_bimonomial

/-- info: 'Bogomolov.ordered_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ordered_blocks

/-- info: 'Bogomolov.biform_to_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biform_to_blocks

/-- info: 'Bogomolov.QuarticLift.stage_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.stage_dist

/-- info: 'Bogomolov.QuarticLift.green_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_limit

/-- info: 'Bogomolov.QuarticLift.green_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_error

/-- info: 'Bogomolov.QuarticLift.green_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_uniform

/-- info: 'Bogomolov.QuarticLift.stage_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.stage_scale

/-- info: 'Bogomolov.QuarticLift.green_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_scale

/-- info: 'Bogomolov.QuarticLift.green_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_step

/-- info: 'Bogomolov.QuarticLift.green_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_iterate

/-- info: 'Bogomolov.QuarticLift.green_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_unique

/-- info: 'Bogomolov.QuarticLift.green_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_good

/-- info: 'Bogomolov.QuarticLift.stage_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.stage_map

/-- info: 'Bogomolov.QuarticLift.green_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_map

/-- info: 'Bogomolov.QuarticLift.green_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_power

/-- info: 'Bogomolov.Trig.centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.centred

/-- info: 'Bogomolov.direction_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.direction_centred

/-- info: 'Bogomolov.centred_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.centred_bound

/-- info: 'Bogomolov.centred_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.centred_integral

/-- info: 'Bogomolov.pairing_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairing_centred

/-- info: 'Bogomolov.tangent_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tangent_measurable

/-- info: 'Bogomolov.mean_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mean_width

/-- info: 'Bogomolov.energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.energy_bound

/-- info: 'Bogomolov.hess_centred_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hess_centred_bound

/-- info: 'Bogomolov.hess_centred_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hess_centred_energy

/-- info: 'Bogomolov.geo_measurable_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_measurable_pieces

/-- info: 'Bogomolov.geo_ennreal_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_ennreal_limit

/-- info: 'Bogomolov.geo_area_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_area_formula

/-- info: 'Bogomolov.pencilEquation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilEquation_zero

/-- info: 'Bogomolov.pencilEquation_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilEquation_eval

/-- info: 'Bogomolov.pencilEquation_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilEquation_step

/-- info: 'Bogomolov.pencil_kernel_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_kernel_finite

/-- info: 'Bogomolov.pencil_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_kernel

/-- info: 'Bogomolov.pivot_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pivot_det

/-- info: 'Bogomolov.rectangular_minor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rectangular_minor

/-- info: 'Bogomolov.pivot_adjugate_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pivot_adjugate_entry

/-- info: 'Bogomolov.outer_minor_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.outer_minor_identity

/-- info: 'Bogomolov.outerVector_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.outerVector_ne

/-- info: 'Bogomolov.independent_of_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.independent_of_minors

/-- info: 'Bogomolov.outerFamily_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.outerFamily_independent

/-- info: 'Bogomolov.finite_form_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finite_form_tests

/-- info: 'Bogomolov.countable_form_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.countable_form_tests

/-- info: 'Bogomolov.countable_hyperplane_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.countable_hyperplane_tests

/-- info: 'Bogomolov.vanish_homogeneous_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanish_homogeneous_iff

/-- info: 'Bogomolov.vanishingSet_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanishingSet_closed

/-- info: 'Bogomolov.ideal_in_vanishingSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ideal_in_vanishingSet

/-- info: 'Bogomolov.vanishingSet_locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanishingSet_locus

/-- info: 'Bogomolov.prime_locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.prime_locus

/-- info: 'Bogomolov.irreducible_of_locus_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.irreducible_of_locus_prime

/-- info: 'Bogomolov.geo_generic_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_filter

/-- info: 'Bogomolov.generic_jet_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.generic_jet_lift

/-- info: 'Bogomolov.jet_submersion_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jet_submersion_dense

/-- info: 'Bogomolov.biTensor_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biTensor_hom

/-- info: 'Bogomolov.eval_biTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.eval_biTensor

/-- info: 'Bogomolov.biform_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biform_scale

/-- info: 'Bogomolov.QuarticLift.valid_scale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.valid_scale_iff

/-- info: 'Bogomolov.QuarticLift.mk_mem_locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.mk_mem_locus

/-- info: 'Bogomolov.coordNorm_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordNorm_continuous

/-- info: 'Bogomolov.homogeneousEval_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.homogeneousEval_continuous

/-- info: 'Bogomolov.QuarticLift.step_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.step_continuous

/-- info: 'Bogomolov.QuarticLift.stage_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.stage_continuous

/-- info: 'Bogomolov.QuarticLift.green_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_continuous

/-- info: 'Bogomolov.QuarticLift.locus_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.locus_continuousOn

/-- info: 'Bogomolov.QuarticLift.certified_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.certified_closed

/-- info: 'Bogomolov.QuarticLift.locus_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.locus_closed

/-- info: 'Bogomolov.finiteLocalSupport.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finiteLocalSupport.support

/-- info: 'Bogomolov.finiteLocalSupport.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finiteLocalSupport.add

/-- info: 'Bogomolov.finiteLocalSupport.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finiteLocalSupport.sub

/-- info: 'Bogomolov.finiteLocalSupport.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finiteLocalSupport.mul

/-- info: 'Bogomolov.placeMean_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.placeMean_add

/-- info: 'Bogomolov.placeMean_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.placeMean_sub

/-- info: 'Bogomolov.placeMean_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.placeMean_mul

/-- info: 'Bogomolov.unit_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.unit_outside

/-- info: 'Bogomolov.coordinates_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordinates_integral

/-- info: 'Bogomolov.norm_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.norm_outside

/-- info: 'Bogomolov.coordLog_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordLog_support

/-- info: 'Bogomolov.placeMean_coordLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.placeMean_coordLog

/-- info: 'Bogomolov.placeMean_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.placeMean_principal

/-- info: 'Bogomolov.placeMean_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.placeMean_tendsto

/-- info: 'Bogomolov.entryCov_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.entryCov_scale

/-- info: 'Bogomolov.entryCov_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.entryCov_add

/-- info: 'Bogomolov.cov_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cov_integrable

/-- info: 'Bogomolov.MeanDiagonal.diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MeanDiagonal.diag

/-- info: 'Bogomolov.generator_cov_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.generator_cov_identity

/-- info: 'Bogomolov.flow_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.flow_identity

/-- info: 'Bogomolov.geo_preimage_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_preimage_measurable

/-- info: 'Bogomolov.geo_area_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_area_measure

/-- info: 'Bogomolov.geo_area_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_area_lintegral

/-- info: 'Bogomolov.geo_area_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_area_integral

/-- info: 'Bogomolov.geo_fiber_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_fiber_mass

/-- info: 'Bogomolov.geo_area_finite_projections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_area_finite_projections

/-- info: 'Bogomolov.parameterMap_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.parameterMap_monomial

/-- info: 'Bogomolov.parameterMap_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.parameterMap_sum

/-- info: 'Bogomolov.pencilInclude_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilInclude_span

/-- info: 'Bogomolov.pencilInclude_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilInclude_rank

/-- info: 'Bogomolov.parameterMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.parameterMap_injective

/-- info: 'Bogomolov.parameterMap_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.parameterMap_cover

/-- info: 'Bogomolov.parameterTensor_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.parameterTensor_domain

/-- info: 'Bogomolov.parameterEquation_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.parameterEquation_ne

/-- info: 'Bogomolov.pencilEval_include' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilEval_include

/-- info: 'Bogomolov.outer_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.outer_height

/-- info: 'Bogomolov.vector_pow_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vector_pow_ne

/-- info: 'Bogomolov.det_entries_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.det_entries_height

/-- info: 'Bogomolov.outer_minor_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.outer_minor_lower

/-- info: 'Bogomolov.outer_minor_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.outer_minor_upper

/-- info: 'Bogomolov.line_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.line_evaluation

/-- info: 'Bogomolov.line_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.line_nonzero

/-- info: 'Bogomolov.ae_polynomial_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ae_polynomial_nonzero

/-- info: 'Bogomolov.ae_algebraicIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ae_algebraicIndependent

/-- info: 'Bogomolov.dies_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dies_shift

/-- info: 'Bogomolov.Dies.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Dies.add

/-- info: 'Bogomolov.homogeneous_prime_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.homogeneous_prime_above

/-- info: 'Bogomolov.hyperplane_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hyperplane_step

/-- info: 'Bogomolov.proPoint_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.proPoint_reads

/-- info: 'Bogomolov.Reads.smul_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Reads.smul_of_le

/-- info: 'Bogomolov.proj_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.proj_topology

/-- info: 'Bogomolov.proPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.proPoint_mem

/-- info: 'Bogomolov.projectivelyClosed_of_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectivelyClosed_of_embedding

/-- info: 'Bogomolov.normJet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normJet_eq

/-- info: 'Bogomolov.normJet_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normJet_smul

/-- info: 'Bogomolov.jet_homogeneous_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jet_homogeneous_smul

/-- info: 'Bogomolov.ConeJet.ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConeJet.ambient

/-- info: 'Bogomolov.ConeJet.smul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConeJet.smul_zero

/-- info: 'Bogomolov.coneJet_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coneJet_const

/-- info: 'Bogomolov.GeoMap.jet_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.jet_fst

/-- info: 'Bogomolov.GeoMap.jet_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.jet_smul

/-- info: 'Bogomolov.GeoMap.Live.ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.Live.ne

/-- info: 'Bogomolov.GeoMap.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.agree

/-- info: 'Bogomolov.GeoMap.normalized_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.normalized_agree

/-- info: 'Bogomolov.GeoMap.jet_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.jet_zero

/-- info: 'Bogomolov.QuarticLift.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.weight_pos

/-- info: 'Bogomolov.QuarticLift.weight_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.weight_scale

/-- info: 'Bogomolov.QuarticLift.weight_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.weight_iterate

/-- info: 'Bogomolov.QuarticLift.weight_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.weight_good

/-- info: 'Bogomolov.lineGenerator_spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineGenerator_spans

/-- info: 'Bogomolov.QuarticLift.fiberNorm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.fiberNorm_nonneg

/-- info: 'Bogomolov.QuarticLift.fiberNorm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.fiberNorm_eq_zero

/-- info: 'Bogomolov.QuarticLift.fiberNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.fiberNorm_smul

/-- info: 'Bogomolov.QuarticLift.fiberNorm_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.fiberNorm_add

/-- info: 'Bogomolov.QuarticLift.fiberNorm_ultra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.fiberNorm_ultra

/-- info: 'Bogomolov.QuarticLift.fiberNorm_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.fiberNorm_repr

/-- info: 'Bogomolov.QuarticLift.linear_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.linear_norm

/-- info: 'Bogomolov.QuarticLift.weight_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.weight_continuous

/-- info: 'Bogomolov.QuarticLift.linear_norm_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.linear_norm_continuous

/-- info: 'Bogomolov.lineLift_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineLift_nonzero

/-- info: 'Bogomolov.lineBracket_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineBracket_zero

/-- info: 'Bogomolov.lineFrame_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineFrame_nonzero

/-- info: 'Bogomolov.lineModulus_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineModulus_zero

/-- info: 'Bogomolov.lineGreenMean_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineGreenMean_zero

/-- info: 'Bogomolov.gauss_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gauss_affine

/-- info: 'Bogomolov.lineModulus_gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineModulus_gauss

/-- info: 'Bogomolov.lineGreenMean_gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineGreenMean_gauss

/-- info: 'Bogomolov.lineModulus_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineModulus_support

/-- info: 'Bogomolov.lineFrame_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineFrame_support

/-- info: 'Bogomolov.lineGreen_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineGreen_support

/-- info: 'Bogomolov.lineGreen_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lineGreen_product

/-- info: 'Bogomolov.QuarticLift.good_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.good_outside

/-- info: 'Bogomolov.QuarticLift.model_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.model_outside

/-- info: 'Bogomolov.QuarticLift.green_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_support

/-- info: 'Bogomolov.QuarticLift.stage_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.stage_support

/-- info: 'Bogomolov.QuarticLift.global_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.global_limit

/-- info: 'Bogomolov.QuarticLift.global_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.global_nonneg

/-- info: 'Bogomolov.QuarticLift.global_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.global_scale

/-- info: 'Bogomolov.QuarticLift.global_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.global_step

/-- info: 'Bogomolov.QuarticLift.global_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.global_map

/-- info: 'Bogomolov.QuarticLift.global_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.global_error

/-- info: 'Bogomolov.QuarticLift.stage_global_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.stage_global_error

/-- info: 'Bogomolov.TorusSample.coeff_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.coeff_integrable

/-- info: 'Bogomolov.TorusSample.integrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.integrate

/-- info: 'Bogomolov.TorusSample.approx_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.approx_gap

/-- info: 'Bogomolov.geo_chart_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_chart_metric

/-- info: 'Bogomolov.geo_volume_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_volume_ball

/-- info: 'Bogomolov.geo_area_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_area_ball

/-- info: 'Bogomolov.geo_det_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_det_curve

/-- info: 'Bogomolov.geo_det_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_det_initial

/-- info: 'Bogomolov.geo_det_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_det_direction

/-- info: 'Bogomolov.geo_product_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_product_smooth

/-- info: 'Bogomolov.geo_det_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_det_smooth

/-- info: 'Bogomolov.localSingle_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.localSingle_open

/-- info: 'Bogomolov.singular_of_not_localSingle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.singular_of_not_localSingle

/-- info: 'Bogomolov.regular_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.regular_partition

/-- info: 'Bogomolov.multiplicity_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.multiplicity_inj

/-- info: 'Bogomolov.multiplicity_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.multiplicity_union

/-- info: 'Bogomolov.multiplicity_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.multiplicity_regular

/-- info: 'Bogomolov.regular_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.regular_integral

/-- info: 'Bogomolov.multiplicity_change_of_variables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.multiplicity_change_of_variables

/-- info: 'Bogomolov.arith_map_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_map_rank

/-- info: 'Bogomolov.arith_map_rank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_map_rank_eq

/-- info: 'Bogomolov.restrictSeries_fg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.restrictSeries_fg

/-- info: 'Bogomolov.restrictSeries_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.restrictSeries_mem

/-- info: 'Bogomolov.PencilRegular.rank_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PencilRegular.rank_cut

/-- info: 'Bogomolov.PencilRegular.rank_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PencilRegular.rank_ratio

/-- info: 'Bogomolov.biSpaceRank_step_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpaceRank_step_le

/-- info: 'Bogomolov.projective_cut_alternative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projective_cut_alternative

/-- info: 'Bogomolov.outerVector_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.outerVector_mem

/-- info: 'Bogomolov.outer_span_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.outer_span_mono

/-- info: 'Bogomolov.outer_span_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.outer_span_eq

/-- info: 'Bogomolov.basis_vectors_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.basis_vectors_span

/-- info: 'Bogomolov.basis_vectors_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.basis_vectors_independent

/-- info: 'Bogomolov.frameOf_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.frameOf_span

/-- info: 'Bogomolov.frameOf_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.frameOf_independent

/-- info: 'Bogomolov.outer_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.outer_rank

/-- info: 'Bogomolov.absHeight_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_reindex

/-- info: 'Bogomolov.grassHeight_of_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grassHeight_of_basis

/-- info: 'Bogomolov.grassHeight_span_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grassHeight_span_eq

/-- info: 'Bogomolov.grassHeight_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grassHeight_outer

/-- info: 'Bogomolov.height_from_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.height_from_steps

/-- info: 'Bogomolov.zariski_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.zariski_restrict

/-- info: 'Bogomolov.locus_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.locus_restrict

/-- info: 'Bogomolov.hilbert_krull_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_krull_univ

/-- info: 'Bogomolov.hilbert_krull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_krull

/-- info: 'Bogomolov.Reads.proPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Reads.proPoint_eq

/-- info: 'Bogomolov.Reads.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Reads.smul

/-- info: 'Bogomolov.Reads.eq_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Reads.eq_of_smul

/-- info: 'Bogomolov.exists_cone_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.exists_cone_point

/-- info: 'Bogomolov.exists_reads_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.exists_reads_closed

/-- info: 'Bogomolov.KummerPresentation.entry_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.entry_ne

/-- info: 'Bogomolov.addChart_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.addChart_value

/-- info: 'Bogomolov.GeoMap.Live.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.Live.add

/-- info: 'Bogomolov.GeoMap.ident_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.ident_live

/-- info: 'Bogomolov.GeoMap.const_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.const_live

/-- info: 'Bogomolov.GeoMap.jet_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.jet_ident

/-- info: 'Bogomolov.GeoMap.jet_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.jet_const

/-- info: 'Bogomolov.GeoMap.jet_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.jet_add

/-- info: 'Bogomolov.GeoMap.Live.back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.Live.back

/-- info: 'Bogomolov.GeoMap.velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.velocity

/-- info: 'Bogomolov.velocity_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.velocity_smul

/-- info: 'Bogomolov.velocity_translated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.velocity_translated

/-- info: 'Bogomolov.velocity_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.velocity_origin

/-- info: 'Bogomolov.circle_line_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.circle_line_log

/-- info: 'Bogomolov.log_max_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.log_max_exp

/-- info: 'Bogomolov.archLineLog_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archLineLog_circle

/-- info: 'Bogomolov.archLineLog_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archLineLog_integrable

/-- info: 'Bogomolov.archLineGreen_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archLineGreen_circle

/-- info: 'Bogomolov.RadialMetric.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RadialMetric.cancellation

/-- info: 'Bogomolov.LineDivisor.radius_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.radius_zero

/-- info: 'Bogomolov.LineDivisor.curvature_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.curvature_term

/-- info: 'Bogomolov.LineDivisor.horizontal_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.horizontal_term

/-- info: 'Bogomolov.LineDivisor.local_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.local_formula

/-- info: 'Bogomolov.LineDivisor.potential_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.potential_support

/-- info: 'Bogomolov.LineDivisor.pair_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.pair_support

/-- info: 'Bogomolov.LineDivisor.horizontal_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.horizontal_support

/-- info: 'Bogomolov.LineDivisor.local_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.local_support

/-- info: 'Bogomolov.QuarticLift.model_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.model_map

/-- info: 'Bogomolov.KummerPresentation.height_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.height_decomposition

/-- info: 'Bogomolov.KummerPresentation.height_over_pointField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.height_over_pointField

/-- info: 'Bogomolov.KummerPresentation.adelic_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.adelic_height

/-- info: 'Bogomolov.TorusSample.proj_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.proj_integrable

/-- info: 'Bogomolov.TorusSample.mean_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_inner

/-- info: 'Bogomolov.TorusSample.mean_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_symmetric

/-- info: 'Bogomolov.TorusSample.mean_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_quadratic

/-- info: 'Bogomolov.TorusSample.square_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.square_integrable

/-- info: 'Bogomolov.TorusSample.mean_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_range

/-- info: 'Bogomolov.TorusSample.mean_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_zero_iff

/-- info: 'Bogomolov.TorusSample.mean_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_kernel

/-- info: 'Bogomolov.TorusSample.mean_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_trace

/-- info: 'Bogomolov.combinedEntry_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.combinedEntry_integrable

/-- info: 'Bogomolov.PlaceCovariance.entry_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PlaceCovariance.entry_bound

/-- info: 'Bogomolov.blockIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blockIntegral_eq

/-- info: 'Bogomolov.blockIntegral_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blockIntegral_lower

/-- info: 'Bogomolov.trace_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.trace_integrable

/-- info: 'Bogomolov.trace_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.trace_nonneg

/-- info: 'Bogomolov.diagonalIntegral_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonalIntegral_zero

/-- info: 'Bogomolov.vertical_undifferentiated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vertical_undifferentiated

/-- info: 'Bogomolov.verticalIntegral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.verticalIntegral_le

/-- info: 'Bogomolov.partialTrace_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.partialTrace_mean

/-- info: 'Bogomolov.geo_area_density_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_area_density_bounds

/-- info: 'Bogomolov.geo_area_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_area_density

/-- info: 'Bogomolov.geoGramOp_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGramOp_unit

/-- info: 'Bogomolov.geoPseudo_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPseudo_left

/-- info: 'Bogomolov.geoPseudo_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPseudo_equation

/-- info: 'Bogomolov.geoPseudo_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPseudo_inner

/-- info: 'Bogomolov.geoPseudo_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPseudo_projection

/-- info: 'Bogomolov.geoGramOp_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGramOp_smooth

/-- info: 'Bogomolov.geoPseudo_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPseudo_smooth

/-- info: 'Bogomolov.geo_injective_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_injective_open

/-- info: 'Bogomolov.cutLinear_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutLinear_apply

/-- info: 'Bogomolov.cutJac_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutJac_matrix

/-- info: 'Bogomolov.cutJac_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutJac_det

/-- info: 'Bogomolov.cutJac_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cutJac_formula

/-- info: 'Bogomolov.combined_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.combined_density

/-- info: 'Bogomolov.cut_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cut_multiplicity

/-- info: 'Bogomolov.mixedJacobian_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedJacobian_average

/-- info: 'Bogomolov.jacKernel_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jacKernel_continuous

/-- info: 'Bogomolov.mixedJacobian_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedJacobian_ae

/-- info: 'Bogomolov.affine_crofton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.affine_crofton

/-- info: 'Bogomolov.powerSize_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSize_zero_left

/-- info: 'Bogomolov.arith_unit_fg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_unit_fg

/-- info: 'Bogomolov.PowerOrder.ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PowerOrder.ne_bot

/-- info: 'Bogomolov.PowerOrder.increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PowerOrder.increasing

/-- info: 'Bogomolov.PowerOrder.pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PowerOrder.pencil

/-- info: 'Bogomolov.PowerOrder.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PowerOrder.restrict

/-- info: 'Bogomolov.translated_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_mem

/-- info: 'Bogomolov.translated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_iff

/-- info: 'Bogomolov.translated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_le

/-- info: 'Bogomolov.translated_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_rank

/-- info: 'Bogomolov.translated_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_finite

/-- info: 'Bogomolov.translated_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_mul

/-- info: 'Bogomolov.translated_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_comp

/-- info: 'Bogomolov.translated_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_comm

/-- info: 'Bogomolov.translated_subset_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_subset_mul

/-- info: 'Bogomolov.translated_product_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_product_le

/-- info: 'Bogomolov.translated_product_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_product_eq

/-- info: 'Bogomolov.translated_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_disjoint

/-- info: 'Bogomolov.translated_rank_increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_rank_increase

/-- info: 'Bogomolov.seriesColon_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesColon_mem

/-- info: 'Bogomolov.seriesColon_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesColon_mul

/-- info: 'Bogomolov.seriesColon_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesColon_finite

/-- info: 'Bogomolov.seriesColon_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesColon_rank_le

/-- info: 'Bogomolov.seriesColon_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesColon_bot

/-- info: 'Bogomolov.seriesColon_curry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesColon_curry

/-- info: 'Bogomolov.biSpace_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_succ

/-- info: 'Bogomolov.seriesColon_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesColon_step

/-- info: 'Bogomolov.seriesColon_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesColon_start

/-- info: 'Bogomolov.project_minor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.project_minor

/-- info: 'Bogomolov.arith_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_complement

/-- info: 'Bogomolov.grassHeight_ker_add_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grassHeight_ker_add_image

/-- info: 'Bogomolov.grassHeight_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grassHeight_projection

/-- info: 'Bogomolov.coordinate_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordinate_section

/-- info: 'Bogomolov.section_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.section_linear

/-- info: 'Bogomolov.linearSeries_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linearSeries_finite

/-- info: 'Bogomolov.sectionSample_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSample_eq

/-- info: 'Bogomolov.sectionSample_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSample_span

/-- info: 'Bogomolov.linearSeries_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linearSeries_ext

/-- info: 'Bogomolov.sectionMinor_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionMinor_apply

/-- info: 'Bogomolov.sectionMinor_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionMinor_coordinate

/-- info: 'Bogomolov.chartMinor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chartMinor_eq

/-- info: 'Bogomolov.chartMinor_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chartMinor_nonzero

/-- info: 'Bogomolov.section_interpolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.section_interpolate

/-- info: 'Bogomolov.sectionCoordinates_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionCoordinates_nonzero

/-- info: 'Bogomolov.linearSeries_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linearSeries_rank

/-- info: 'Bogomolov.veronese_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.veronese_outer

/-- info: 'Bogomolov.tensor_evaluationSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tensor_evaluationSpace

/-- info: 'Bogomolov.evaluation_rank_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.evaluation_rank_outer

/-- info: 'Bogomolov.grassHeight_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grassHeight_reindex

/-- info: 'Bogomolov.segre_grass_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.segre_grass_bounds

/-- info: 'Bogomolov.hilbertMean_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbertMean_outer

/-- info: 'Bogomolov.weightedRows_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weightedRows_det

/-- info: 'Bogomolov.weightedRows_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weightedRows_height

/-- info: 'Bogomolov.diff_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diff_rational

/-- info: 'Bogomolov.eventual_top_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.eventual_top_difference

/-- info: 'Bogomolov.projectiveDegree_of_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveDegree_of_asymptotic

/-- info: 'Bogomolov.JetSplit.left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSplit.left

/-- info: 'Bogomolov.JetSplit.right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSplit.right

/-- info: 'Bogomolov.JetSplit.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSplit.add

/-- info: 'Bogomolov.JetSplit.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSplit.mul

/-- info: 'Bogomolov.JetSplit.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSplit.inv

/-- info: 'Bogomolov.jetSplit_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jetSplit_poly

/-- info: 'Bogomolov.normJet_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normJet_split

/-- info: 'Bogomolov.velocity_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.velocity_split

/-- info: 'Bogomolov.velocity_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.velocity_const

/-- info: 'Bogomolov.velocity_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.velocity_add

/-- info: 'Bogomolov.GeoMap.Live.rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.Live.rescale

/-- info: 'Bogomolov.velocity_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.velocity_transport

/-- info: 'Bogomolov.arith_place_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_place_sum

/-- info: 'Bogomolov.arith_place_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_place_nonpos

/-- info: 'Bogomolov.LineDivisor.horizontal_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.horizontal_formula

/-- info: 'Bogomolov.LineDivisor.inter_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.inter_formula

/-- info: 'Bogomolov.LineDivisor.inter_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.inter_symm

/-- info: 'Bogomolov.LineDivisor.dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.dirichlet

/-- info: 'Bogomolov.LineDivisor.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.index

/-- info: 'Bogomolov.LineDivisor.index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineDivisor.index_eq

/-- info: 'Bogomolov.QuarticLift.sectionNorm_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.sectionNorm_mk

/-- info: 'Bogomolov.QuarticLift.sectionNorm_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.sectionNorm_mul

/-- info: 'Bogomolov.QuarticLift.sectionNorm_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.sectionNorm_pow

/-- info: 'Bogomolov.QuarticLift.sectionNorm_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.sectionNorm_coord

/-- info: 'Bogomolov.QuarticLift.sectionNorm_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.sectionNorm_continuous

/-- info: 'Bogomolov.QuarticLift.sectionLog_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.sectionLog_mk

/-- info: 'Bogomolov.QuarticLift.section_unit_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.section_unit_outside

/-- info: 'Bogomolov.QuarticLift.sectionMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.sectionMean

/-- info: 'Bogomolov.KummerPresentation.section_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.section_height

/-- info: 'Bogomolov.TorusSample.projection_on_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.projection_on_plane

/-- info: 'Bogomolov.projection_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projection_complex

/-- info: 'Bogomolov.TorusSample.mean_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_complex

/-- info: 'Bogomolov.TorusSample.mean_pow_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_pow_complex

/-- info: 'Bogomolov.TorusSample.proj_correlation_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.proj_correlation_integrable

/-- info: 'Bogomolov.TorusSample.mean_J_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_J_inner

/-- info: 'Bogomolov.TorusSample.mean_on_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_on_frame

/-- info: 'Bogomolov.TorusSample.frame_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.frame_diagonal

/-- info: 'Bogomolov.TorusSample.frequency_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.frequency_inner

/-- info: 'Bogomolov.TorusSample.frequency_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.frequency_range

/-- info: 'Bogomolov.TorusSample.frequency_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.frequency_sum

/-- info: 'Bogomolov.TorusSample.frequency_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.frequency_pos

/-- info: 'Bogomolov.TorusSample.full_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.full_tangent

/-- info: 'Bogomolov.TorusSample.frequencies_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.frequencies_eq

/-- info: 'Bogomolov.simultaneous_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.simultaneous_frames

/-- info: 'Bogomolov.integrated_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integrated_entry

/-- info: 'Bogomolov.PlaceCovariance.heat_trig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PlaceCovariance.heat_trig

/-- info: 'Bogomolov.PlaceCovariance.heat_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PlaceCovariance.heat_continuous

/-- info: 'Bogomolov.arch_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_linear

/-- info: 'Bogomolov.TorusSample.tangent_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.tangent_integrable

/-- info: 'Bogomolov.arch_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_energy

/-- info: 'Bogomolov.geo_gram_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_gram_det

/-- info: 'Bogomolov.geoJacobian_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoJacobian_smooth

/-- info: 'Bogomolov.geoJacobian_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoJacobian_comp

/-- info: 'Bogomolov.geo_gram_tangent_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_gram_tangent_variation

/-- info: 'Bogomolov.geo_gram_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_gram_jet

/-- info: 'Bogomolov.geo_gram_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_gram_variation

/-- info: 'Bogomolov.geo_jacobian_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_jacobian_variation

/-- info: 'Bogomolov.affineWeight_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.affineWeight_mass

/-- info: 'Bogomolov.multiplicity_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.multiplicity_measurable

/-- info: 'Bogomolov.ae_chartAssembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ae_chartAssembly

/-- info: 'Bogomolov.slices_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.slices_mem

/-- info: 'Bogomolov.slices_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.slices_zero

/-- info: 'Bogomolov.slices_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.slices_le

/-- info: 'Bogomolov.SliceKernel.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SliceKernel.step

/-- info: 'Bogomolov.slice_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.slice_finite

/-- info: 'Bogomolov.power_rank_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.power_rank_monotone

/-- info: 'Bogomolov.SliceKernel.rank_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SliceKernel.rank_estimate

/-- info: 'Bogomolov.arith_bounded_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_bounded_slope

/-- info: 'Bogomolov.LinearGrowth.unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LinearGrowth.unbounded

/-- info: 'Bogomolov.arith_grow_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_grow_recurrence

/-- info: 'Bogomolov.LinearGrowth.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LinearGrowth.strict

/-- info: 'Bogomolov.translated_stable_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_stable_mul

/-- info: 'Bogomolov.translated_stable_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.translated_stable_times

/-- info: 'Bogomolov.LinearGrowth.stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LinearGrowth.stabilizer

/-- info: 'Bogomolov.PencilRegular.colon_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PencilRegular.colon_lead

/-- info: 'Bogomolov.colon_kernel_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.colon_kernel_finite

/-- info: 'Bogomolov.colon_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.colon_kernel

/-- info: 'Bogomolov.arith_height_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_height_sum

/-- info: 'Bogomolov.sectionSlope_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSlope_smul

/-- info: 'Bogomolov.sectionSlope_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSlope_height

/-- info: 'Bogomolov.sectionSlope_zero_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSlope_zero_bound

/-- info: 'Bogomolov.sectionSlope_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSlope_coordinate

/-- info: 'Bogomolov.sectionSlope_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSlope_evaluation

/-- info: 'Bogomolov.arith_limsup_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_limsup_double

/-- info: 'Bogomolov.hilbertMean_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbertMean_surjective

/-- info: 'Bogomolov.square_arithmetic_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.square_arithmetic_bounds

/-- info: 'Bogomolov.arithmeticMeanSeq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithmeticMeanSeq_nonneg

/-- info: 'Bogomolov.PolarizedModel.iterated_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.iterated_bounds

/-- info: 'Bogomolov.PolarizedModel.square_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.square_mean

/-- info: 'Bogomolov.biform_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biform_diagonal

/-- info: 'Bogomolov.block_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.block_tensor

/-- info: 'Bogomolov.diagonal_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonal_lift

/-- info: 'Bogomolov.hilbert_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_restriction

/-- info: 'Bogomolov.diagonal_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonal_range

/-- info: 'Bogomolov.diagonal_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonal_dimension

/-- info: 'Bogomolov.dilate_top_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dilate_top_difference

/-- info: 'Bogomolov.degree_from_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.degree_from_subsequence

/-- info: 'Bogomolov.normalized_degree_from_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normalized_degree_from_subsequence

/-- info: 'Bogomolov.JetSection.speed_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.speed_const

/-- info: 'Bogomolov.JetSection.dualAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.dualAdd

/-- info: 'Bogomolov.JetSection.speed_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.speed_add

/-- info: 'Bogomolov.JetSection.speed_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.speed_sub

/-- info: 'Bogomolov.JetSection.speed_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.speed_sum

/-- info: 'Bogomolov.JetSection.speed_difference_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.speed_difference_sum

/-- info: 'Bogomolov.LineAtlas.potential_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.potential_add

/-- info: 'Bogomolov.LineAtlas.potential_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.potential_smul

/-- info: 'Bogomolov.LineAtlas.degree_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.degree_add

/-- info: 'Bogomolov.LineAtlas.degree_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.degree_smul

/-- info: 'Bogomolov.LineAtlas.height_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.height_add

/-- info: 'Bogomolov.LineAtlas.height_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.height_smul

/-- info: 'Bogomolov.LineAtlas.pair_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.pair_add

/-- info: 'Bogomolov.LineAtlas.pair_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.pair_smul

/-- info: 'Bogomolov.LineAtlas.inter_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.inter_add

/-- info: 'Bogomolov.LineAtlas.inter_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.inter_smul

/-- info: 'Bogomolov.LineAtlas.section_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.section_index

/-- info: 'Bogomolov.LineAtlas.square_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.square_index

/-- info: 'Bogomolov.LineAtlas.square_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.square_diagonal

/-- info: 'Bogomolov.LineAtlas.square_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LineAtlas.square_product

/-- info: 'Bogomolov.ToricLine.local_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ToricLine.local_pair

/-- info: 'Bogomolov.ToricLine.boundary_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ToricLine.boundary_support

/-- info: 'Bogomolov.ToricLine.hilbert_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ToricLine.hilbert_exact

/-- info: 'Bogomolov.arith_quadratic_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_quadratic_limit

/-- info: 'Bogomolov.ToricLine.hilbert_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ToricLine.hilbert_limit

/-- info: 'Bogomolov.completedValue_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.completedValue_apply

/-- info: 'Bogomolov.completedValue_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.completedValue_continuous

/-- info: 'Bogomolov.nonarch_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.nonarch_extension

/-- info: 'Bogomolov.QuarticLift.good_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.good_map

/-- info: 'Bogomolov.QuarticLift.green_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_extension

/-- info: 'Bogomolov.QuarticLift.section_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.section_extension

/-- info: 'Bogomolov.QuarticLift.green_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_completion

/-- info: 'Bogomolov.QuarticLift.section_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.section_completion

/-- info: 'Bogomolov.QuarticLift.continuous_at_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.continuous_at_completion

/-- info: 'Bogomolov.QuarticLift.good_on_extensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.good_on_extensions

/-- info: 'Bogomolov.QuarticLift.model_on_completions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.model_on_completions

/-- info: 'Bogomolov.projector_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projector_value

/-- info: 'Bogomolov.polyOf_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.polyOf_eval

/-- info: 'Bogomolov.polyOf_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.polyOf_coefficients

/-- info: 'Bogomolov.polyOf_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.polyOf_continuous

/-- info: 'Bogomolov.rational_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rational_inside

/-- info: 'Bogomolov.rational_spectral_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rational_spectral_approx

/-- info: 'Bogomolov.projector_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projector_action

/-- info: 'Bogomolov.charpoly_of_volumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.charpoly_of_volumes

/-- info: 'Bogomolov.simultaneous_frames_of_volumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.simultaneous_frames_of_volumes

/-- info: 'Bogomolov.CycleLift.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.CycleLift.gap

/-- info: 'Bogomolov.PlaceCovariance.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PlaceCovariance.obstruction

/-- info: 'Bogomolov.projective_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projective_reduction

/-- info: 'Bogomolov.band_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_self

/-- info: 'Bogomolov.band_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_eq

/-- info: 'Bogomolov.band_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_card

/-- info: 'Bogomolov.shift_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shift_range

/-- info: 'Bogomolov.bandDegree_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bandDegree_pos

/-- info: 'Bogomolov.bandDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bandDegree_le

/-- info: 'Bogomolov.band_block_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_block_mean

/-- info: 'Bogomolov.band_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_primitive

/-- info: 'Bogomolov.geoProjTrace_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProjTrace_range

/-- info: 'Bogomolov.geo_trace_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_trace_anticomm

/-- info: 'Bogomolov.geo_shape_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_shape_trace

/-- info: 'Bogomolov.geo_div_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_div_smul

/-- info: 'Bogomolov.chart_count_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chart_count_measurable

/-- info: 'Bogomolov.chart_integral_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.chart_integral_measurable

/-- info: 'Bogomolov.crofton_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.crofton_series

/-- info: 'Bogomolov.fsArea_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsArea_of_count

/-- info: 'Bogomolov.arith_block_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_block_sum

/-- info: 'Bogomolov.arith_power_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_power_multiple

/-- info: 'Bogomolov.arith_residue_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_residue_product

/-- info: 'Bogomolov.arith_residue_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_residue_dimension

/-- info: 'Bogomolov.residue_power_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.residue_power_lower

/-- info: 'Bogomolov.dysonRight_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dysonRight_mem

/-- info: 'Bogomolov.dysonRight_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dysonRight_map

/-- info: 'Bogomolov.dyson_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dyson_rank

/-- info: 'Bogomolov.dyson_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dyson_product

/-- info: 'Bogomolov.dysonLeft_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dysonLeft_le

/-- info: 'Bogomolov.dyson_growth_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dyson_growth_bound

/-- info: 'Bogomolov.biSpace_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_nonzero

/-- info: 'Bogomolov.seriesColon_iff_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesColon_iff_mul

/-- info: 'Bogomolov.restrictSeries_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.restrictSeries_ne_bot

/-- info: 'Bogomolov.restrictSeries_colon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.restrictSeries_colon

/-- info: 'Bogomolov.PencilRegular.colon_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PencilRegular.colon_rank

/-- info: 'Bogomolov.SectionProduct.mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionProduct.mul_mem

/-- info: 'Bogomolov.SectionProduct.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionProduct.expand

/-- info: 'Bogomolov.SectionProduct.minor_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionProduct.minor_identity

/-- info: 'Bogomolov.SectionProduct.slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionProduct.slope

/-- info: 'Bogomolov.sparseProjection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sparseProjection_apply

/-- info: 'Bogomolov.sparseProjection_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sparseProjection_det

/-- info: 'Bogomolov.sparseProjection_minor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sparseProjection_minor

/-- info: 'Bogomolov.sparseProjection_minors_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sparseProjection_minors_height

/-- info: 'Bogomolov.sparseProjection_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sparseProjection_height

/-- info: 'Bogomolov.evaluation_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.evaluation_onto

/-- info: 'Bogomolov.hilbert_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_outer

/-- info: 'Bogomolov.projective_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projective_outer

/-- info: 'Bogomolov.evaluation_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.evaluation_veronese

/-- info: 'Bogomolov.hilbert_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_veronese

/-- info: 'Bogomolov.projective_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projective_veronese

/-- info: 'Bogomolov.hilbertMean_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbertMean_veronese

/-- info: 'Bogomolov.PolarizedModel.upperHilbert_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.upperHilbert_square

/-- info: 'Bogomolov.separating_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.separating_linear

/-- info: 'Bogomolov.interpolate_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.interpolate_unit

/-- info: 'Bogomolov.hilbert_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_finite

/-- info: 'Bogomolov.zeroDim_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.zeroDim_card

/-- info: 'Bogomolov.geo_component_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_component_vanish

/-- info: 'Bogomolov.geo_cone_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cone_dense

/-- info: 'Bogomolov.JetSection.vector_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.vector_smul

/-- info: 'Bogomolov.geo_velocity_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_velocity_lift

/-- info: 'Bogomolov.arith_place_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_place_le

/-- info: 'Bogomolov.toricSelf_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricSelf_lower

/-- info: 'Bogomolov.toricSelf_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.toricSelf_upper

/-- info: 'Bogomolov.ToricLine.constant_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ToricLine.constant_support

/-- info: 'Bogomolov.ToricLine.eval_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ToricLine.eval_support

/-- info: 'Bogomolov.ToricLine.boundary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ToricLine.boundary_eq

/-- info: 'Bogomolov.ToricLine.eval_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ToricLine.eval_weight

/-- info: 'Bogomolov.ToricLine.inter_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ToricLine.inter_lower

/-- info: 'Bogomolov.ToricLine.fundamental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ToricLine.fundamental

/-- info: 'Bogomolov.ToricLine.inter_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ToricLine.inter_nonneg

/-- info: 'Bogomolov.metricCone_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCone_mk

/-- info: 'Bogomolov.metricCone_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCone_scale

/-- info: 'Bogomolov.metricCone_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCone_eval

/-- info: 'Bogomolov.metricCone_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCone_image

/-- info: 'Bogomolov.tensorPolynomial_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tensorPolynomial_homogeneous

/-- info: 'Bogomolov.tensorPolynomial_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tensorPolynomial_eval

/-- info: 'Bogomolov.tensorPolynomial_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tensorPolynomial_map

/-- info: 'Bogomolov.QuarticLift.forms_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.forms_homogeneous

/-- info: 'Bogomolov.QuarticLift.eval_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.eval_forms

/-- info: 'Bogomolov.QuarticLift.eval_forms_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.eval_forms_map

/-- info: 'Bogomolov.QuarticLift.certified_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.certified_cone

/-- info: 'Bogomolov.QuarticLift.represents_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.represents_map

/-- info: 'Bogomolov.QuarticLift.step_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.step_cone

/-- info: 'Bogomolov.QuarticLift.iterate_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.iterate_cone

/-- info: 'Bogomolov.QuarticLift.valid_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.valid_cone

/-- info: 'Bogomolov.QuarticLift.valid_cone_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.valid_cone_map

/-- info: 'Bogomolov.lift_spectral_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lift_spectral_polynomial

/-- info: 'Bogomolov.lift_spectral_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lift_spectral_actions

/-- info: 'Bogomolov.covariance_of_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.covariance_of_ordered

/-- info: 'Bogomolov.covariance_at_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.covariance_at_minimum

/-- info: 'Bogomolov.TorusSample.rowBlock_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.rowBlock_transpose

/-- info: 'Bogomolov.TorusSample.rowBlock_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.rowBlock_trace

/-- info: 'Bogomolov.TorusSample.trace_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.trace_pair

/-- info: 'Bogomolov.TorusSample.block_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.block_cross

/-- info: 'Bogomolov.TorusSample.integrate_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.integrate_blocks

/-- info: 'Bogomolov.TorusSample.line_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.line_cross

/-- info: 'Bogomolov.TorusSample.mean_by_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_by_line

/-- info: 'Bogomolov.TorusSample.mean_identify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mean_identify

/-- info: 'Bogomolov.SquareIdentities.covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SquareIdentities.covariance

/-- info: 'Bogomolov.geo_area_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_area_smooth

/-- info: 'Bogomolov.geoPullField_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPullField_smooth

/-- info: 'Bogomolov.geoFlux_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoFlux_smooth

/-- info: 'Bogomolov.geoFlux_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoFlux_zero

/-- info: 'Bogomolov.geoShape_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoShape_inner

/-- info: 'Bogomolov.geo_area_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_area_derivative

/-- info: 'Bogomolov.replication_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replication_sum

/-- info: 'Bogomolov.replication_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replication_zero

/-- info: 'Bogomolov.replication_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replication_step

/-- info: 'Bogomolov.dysonLeft_bi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dysonLeft_bi_le

/-- info: 'Bogomolov.dyson_bigrowth_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dyson_bigrowth_bound

/-- info: 'Bogomolov.smallSeries_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.smallSeries_le

/-- info: 'Bogomolov.smallSeries_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.smallSeries_monotone

/-- info: 'Bogomolov.smallSeries_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.smallSeries_finite

/-- info: 'Bogomolov.smallSeries_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.smallSeries_eq

/-- info: 'Bogomolov.smallSeries_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.smallSeries_rank_le

/-- info: 'Bogomolov.smallSeries_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.smallSeries_witness

/-- info: 'Bogomolov.seriesThresholds_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesThresholds_nonempty

/-- info: 'Bogomolov.seriesThresholds_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesThresholds_bdd

/-- info: 'Bogomolov.seriesMaximum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMaximum_nonneg

/-- info: 'Bogomolov.seriesMaximum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMaximum_bound

/-- info: 'Bogomolov.seriesMaximum_lt_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMaximum_lt_rank

/-- info: 'Bogomolov.seriesDegree_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesDegree_nonneg

/-- info: 'Bogomolov.seriesDegree_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesDegree_bound

/-- info: 'Bogomolov.eval_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.eval_project

/-- info: 'Bogomolov.hilbert_weight_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbert_weight_growth

/-- info: 'Bogomolov.grassHeight_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grassHeight_mono

/-- info: 'Bogomolov.scaled_hilbert_dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scaled_hilbert_dilate

/-- info: 'Bogomolov.veronese_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.veronese_degree

/-- info: 'Bogomolov.integral_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integral_veronese

/-- info: 'Bogomolov.veronese_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.veronese_relative

/-- info: 'Bogomolov.veronese_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.veronese_delta

/-- info: 'Bogomolov.veronese_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.veronese_canonical

/-- info: 'Bogomolov.veronese_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.veronese_minimum

/-- info: 'Bogomolov.veronese_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.veronese_bound

/-- info: 'Bogomolov.geo_closure_map₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_closure_map₂

/-- info: 'Bogomolov.geo_sums_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_sums_closure

/-- info: 'Bogomolov.geo_spanning_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_spanning_tuple

/-- info: 'Bogomolov.transverse_velocity_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.transverse_velocity_span

/-- info: 'Bogomolov.equation_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equation_extension

/-- info: 'Bogomolov.metricCone_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCone_extension

/-- info: 'Bogomolov.finiteConeEquations_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finiteConeEquations_exists

/-- info: 'Bogomolov.finiteConeEquations.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finiteConeEquations.extension

/-- info: 'Bogomolov.metricCone_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCone_map_iff

/-- info: 'Bogomolov.formsEval_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.formsEval_map

/-- info: 'Bogomolov.formsEval_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.formsEval_scale

/-- info: 'Bogomolov.forms_certificate_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.forms_certificate_extension

/-- info: 'Bogomolov.forms_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.forms_nonzero

/-- info: 'Bogomolov.forms_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.forms_norm_bound

/-- info: 'Bogomolov.forms_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.forms_log_bound

/-- info: 'Bogomolov.forms_extension_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.forms_extension_bound

/-- info: 'Bogomolov.metric_normalize_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_normalize_forms

/-- info: 'Bogomolov.QuarticLift.rigid_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.rigid_map

/-- info: 'Bogomolov.QuarticLift.green_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_origin

/-- info: 'Bogomolov.QuarticLift.green_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_congr

/-- info: 'Bogomolov.rigid_lift_of_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rigid_lift_of_forms

/-- info: 'Bogomolov.KummerPresentation.rigid_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.rigid_lift

/-- info: 'Bogomolov.PolarizedModel.rigid_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.rigid_step

/-- info: 'Bogomolov.PolarizedModel.rigid_step_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.rigid_step_extension

/-- info: 'Bogomolov.PolarizedModel.rigid_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.rigid_green

/-- info: 'Bogomolov.mixedSlot_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedSlot_block

/-- info: 'Bogomolov.mixedSlot_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedSlot_sided

/-- info: 'Bogomolov.mixedSlot_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedSlot_cross

/-- info: 'Bogomolov.mixedSlot_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedSlot_off

/-- info: 'Bogomolov.TorusSample.mixed_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mixed_off

/-- info: 'Bogomolov.TorusSample.mixed_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mixed_axis

/-- info: 'Bogomolov.TorusSample.mixed_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mixed_standard

/-- info: 'Bogomolov.TorusSample.band_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.band_degree

/-- info: 'Bogomolov.geo_flux_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_flux_identity

/-- info: 'Bogomolov.geo_fderiv_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_fderiv_integrable

/-- info: 'Bogomolov.geo_fderiv_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_fderiv_integral

/-- info: 'Bogomolov.geo_div_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_div_integral

/-- info: 'Bogomolov.replication_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replication_descent

/-- info: 'Bogomolov.replication_from_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replication_from_pencil

/-- info: 'Bogomolov.replication_successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replication_successor

/-- info: 'Bogomolov.replication_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replication_same

/-- info: 'Bogomolov.power_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.power_replication

/-- info: 'Bogomolov.vanishingSpace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanishingSpace_le

/-- info: 'Bogomolov.vanishingSpace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanishingSpace_zero

/-- info: 'Bogomolov.vanishingSpace_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanishingSpace_step

/-- info: 'Bogomolov.vanishingSpace_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanishingSpace_last

/-- info: 'Bogomolov.divideLinear_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.divideLinear_mul

/-- info: 'Bogomolov.vanishingSpace_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanishingSpace_coeff

/-- info: 'Bogomolov.pencilResidue_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilResidue_apply

/-- info: 'Bogomolov.pencilResidue_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilResidue_image

/-- info: 'Bogomolov.pencilResidue_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilResidue_exchange

/-- info: 'Bogomolov.pencilResidue_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilResidue_kernel

/-- info: 'Bogomolov.pencilResidue_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencilResidue_product

/-- info: 'Bogomolov.sectionMatrix_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionMatrix_nonzero

/-- info: 'Bogomolov.sectionMatrix_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionMatrix_minors

/-- info: 'Bogomolov.sectionSlope_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSlope_sum

/-- info: 'Bogomolov.approximate_maxima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.approximate_maxima

/-- info: 'Bogomolov.seriesDegree_grass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesDegree_grass

/-- info: 'Bogomolov.dyadic_time_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dyadic_time_count

/-- info: 'Bogomolov.dyadic_series_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dyadic_series_level

/-- info: 'Bogomolov.dyadic_series_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dyadic_series_estimate

/-- info: 'Bogomolov.dyadic_degree_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dyadic_degree_lower

/-- info: 'Bogomolov.SectionProduct.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionProduct.rank

/-- info: 'Bogomolov.SectionProduct.small_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionProduct.small_mul

/-- info: 'Bogomolov.SectionProduct.small_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionProduct.small_rank

/-- info: 'Bogomolov.SectionProduct.maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionProduct.maximum

/-- info: 'Bogomolov.arith_limsup_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_limsup_mul

/-- info: 'Bogomolov.PolarizedModel.mean_dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.mean_dilate

/-- info: 'Bogomolov.PolarizedModel.mean_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.mean_veronese

/-- info: 'Bogomolov.PolarizedModel.upperHilbert_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.upperHilbert_veronese

/-- info: 'Bogomolov.PolarizedModel.upperHilbert_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.upperHilbert_bound

/-- info: 'Bogomolov.canonical_veronese_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonical_veronese_error

/-- info: 'Bogomolov.canonical_veronese_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonical_veronese_parallelogram

/-- info: 'Bogomolov.geo_specialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_specialization

/-- info: 'Bogomolov.equationOver_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equationOver_map

/-- info: 'Bogomolov.ProjectiveMetricModel.homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.homogeneous

/-- info: 'Bogomolov.ProjectiveMetricModel.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.scale

/-- info: 'Bogomolov.ProjectiveMetricModel.map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.map_iff

/-- info: 'Bogomolov.ProjectiveMetricModel.geometric_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.geometric_cone

/-- info: 'Bogomolov.ProjectiveMetricModel.original_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.original_cone

/-- info: 'Bogomolov.ProjectiveMetricModel.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.point

/-- info: 'Bogomolov.field_extension_into' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.field_extension_into

/-- info: 'Bogomolov.field_extension_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.field_extension_over

/-- info: 'Bogomolov.ProjectiveMetricModel.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.valid

/-- info: 'Bogomolov.ProjectiveMetricModel.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.step

/-- info: 'Bogomolov.QuarticLift.descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.descend

/-- info: 'Bogomolov.KummerPresentation.projectiveMetricModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.projectiveMetricModel

/-- info: 'Bogomolov.RigidHom.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.scale

/-- info: 'Bogomolov.RigidHom.nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.nonzero

/-- info: 'Bogomolov.RigidHom.act_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.act_map

/-- info: 'Bogomolov.RigidHom.act_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.act_cone

/-- info: 'Bogomolov.RigidHom.eq_on_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.eq_on_cone

/-- info: 'Bogomolov.RigidHom.act_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.act_trans

/-- info: 'Bogomolov.QuarticLift.act_asHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.act_asHom

/-- info: 'Bogomolov.RigidHom.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.unique

/-- info: 'Bogomolov.RigidHom.commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.commutes

/-- info: 'Bogomolov.RigidHom.commutes_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.commutes_extension

/-- info: 'Bogomolov.metric_eval_coeff_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_eval_coeff_smul

/-- info: 'Bogomolov.QuarticLift.adjust_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.adjust_step

/-- info: 'Bogomolov.QuarticLift.adjust_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.adjust_certified

/-- info: 'Bogomolov.QuarticLift.adjust_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.adjust_valid

/-- info: 'Bogomolov.QuarticLift.adjust_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.adjust_green

/-- info: 'Bogomolov.QuarticLift.rigid_adjust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.rigid_adjust

/-- info: 'Bogomolov.boxCoords_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.boxCoords_ne

/-- info: 'Bogomolov.boxCoords_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.boxCoords_scale

/-- info: 'Bogomolov.metricCone_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCone_box

/-- info: 'Bogomolov.segreProduct_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.segreProduct_irreducible

/-- info: 'Bogomolov.segre_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.segre_forms

/-- info: 'Bogomolov.segreProduct_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.segreProduct_swap

/-- info: 'Bogomolov.TorusSample.tangentPair_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.tangentPair_self

/-- info: 'Bogomolov.TorusSample.tangentPair_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.tangentPair_symm

/-- info: 'Bogomolov.TorusSample.laplacian_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.laplacian_expansion

/-- info: 'Bogomolov.TorusSample.pair_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.pair_expansion

/-- info: 'Bogomolov.TorusSample.pair_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.pair_integrable

/-- info: 'Bogomolov.TorusSample.vertical_square_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.vertical_square_integrable

/-- info: 'Bogomolov.TorusSample.laplacian_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.laplacian_integrable

/-- info: 'Bogomolov.TorusSample.stationary_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.stationary_derivative

/-- info: 'Bogomolov.TorusSample.integration_by_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.integration_by_parts

/-- info: 'Bogomolov.TorusSample.laplacian_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.laplacian_energy

/-- info: 'Bogomolov.TorusSample.plane_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.plane_trace

/-- info: 'Bogomolov.TorusSample.plane_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.plane_volume

/-- info: 'Bogomolov.TorusSample.plane_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.plane_integral

/-- info: 'Bogomolov.TorusSample.mixed_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.mixed_power

/-- info: 'Bogomolov.symmetric_of_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.symmetric_of_quadratic

/-- info: 'Bogomolov.TorusSample.identify_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.identify_powers

/-- info: 'Bogomolov.TorusSample.plane_volume_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.plane_volume_smul

/-- info: 'Bogomolov.TorusSample.plane_integral_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.plane_integral_smul

/-- info: 'Bogomolov.pencil_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_residual_bound

/-- info: 'Bogomolov.pencil_filtration_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pencil_filtration_bound

/-- info: 'Bogomolov.replaceMinors_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replaceMinors_column

/-- info: 'Bogomolov.SeriesChart.section_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_mem

/-- info: 'Bogomolov.SeriesChart.section_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_sample

/-- info: 'Bogomolov.SeriesChart.chartMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.chartMatrix_eq

/-- info: 'Bogomolov.SeriesChart.chartMinor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.chartMinor_eq

/-- info: 'Bogomolov.SeriesChart.minors_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.minors_ne

/-- info: 'Bogomolov.SeriesChart.replacement_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.replacement_eq

/-- info: 'Bogomolov.absHeight_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.absHeight_embedding

/-- info: 'Bogomolov.SeriesChart.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.height

/-- info: 'Bogomolov.SeriesChart.slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.slope

/-- info: 'Bogomolov.arithMean_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithMean_add_const

/-- info: 'Bogomolov.averageSlope_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.averageSlope_nonneg

/-- info: 'Bogomolov.averageSlope_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.averageSlope_sum

/-- info: 'Bogomolov.averageSlope_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.averageSlope_bound

/-- info: 'Bogomolov.SectionProduct.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionProduct.average

/-- info: 'Bogomolov.geo_avoid_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_avoid_one

/-- info: 'Bogomolov.geoTensorEval_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTensorEval_tmul

/-- info: 'Bogomolov.geoTensorEval_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTensorEval_nonzero

/-- info: 'Bogomolov.geo_tensor_algClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tensor_algClosed

/-- info: 'Bogomolov.geo_germ_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_zero

/-- info: 'Bogomolov.geo_germ_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_nonzero

/-- info: 'Bogomolov.geo_germ_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_eval

/-- info: 'Bogomolov.geo_germ_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_repr

/-- info: 'Bogomolov.geo_germ_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_vanish

/-- info: 'Bogomolov.geo_germ_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_points

/-- info: 'Bogomolov.geoPoint_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPoint_ne

/-- info: 'Bogomolov.geoPoint_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPoint_separates

/-- info: 'Bogomolov.geoPoint_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPoint_image

/-- info: 'Bogomolov.totallyComplex_of_square_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.totallyComplex_of_square_neg_one

/-- info: 'Bogomolov.complex_field_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.complex_field_extension

/-- info: 'Bogomolov.ConeOver.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConeOver.mono

/-- info: 'Bogomolov.ConeOver.extension_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConeOver.extension_eq

/-- info: 'Bogomolov.cone_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cone_field

/-- info: 'Bogomolov.ProjectiveMetricModel.mk_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.mk_mem

/-- info: 'Bogomolov.ProjectiveMetricModel.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.closed

/-- info: 'Bogomolov.ProjectiveMetricModel.subset_locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.subset_locus

/-- info: 'Bogomolov.ProjectiveMetricModel.green_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.green_continuous

/-- info: 'Bogomolov.ProjectiveMetricModel.section_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.section_continuous

/-- info: 'Bogomolov.ProjectiveMetricModel.linear_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.linear_continuous

/-- info: 'Bogomolov.ProjectiveMetricModel.completed_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.completed_metric

/-- info: 'Bogomolov.ProjectiveMetricModel.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.outside

/-- info: 'Bogomolov.ProjectiveMetricModel.point_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.point_field

/-- info: 'Bogomolov.ProjectiveMetricModel.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.height

/-- info: 'Bogomolov.ProjectiveMetricModel.section_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.section_height

/-- info: 'Bogomolov.KummerPresentation.adelic_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.adelic_metric

/-- info: 'Bogomolov.RigidHom.act_cone_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.act_cone_extension

/-- info: 'Bogomolov.RigidHom.iterate_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.iterate_extension

/-- info: 'Bogomolov.RigidHom.green_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.green_pullback

/-- info: 'Bogomolov.RigidHom.weight_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.weight_pullback

/-- info: 'Bogomolov.RigidHom.section_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.section_pullback

/-- info: 'Bogomolov.RigidHom.green_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.green_point

/-- info: 'Bogomolov.boxCoords_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.boxCoords_map

/-- info: 'Bogomolov.metricCone_segre_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCone_segre_eval

/-- info: 'Bogomolov.rigid_product_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rigid_product_step

/-- info: 'Bogomolov.rigid_product_step_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rigid_product_step_extension

/-- info: 'Bogomolov.rigid_product_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rigid_product_iterate

/-- info: 'Bogomolov.rigid_product_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rigid_product_green

/-- info: 'Bogomolov.TorusSample.verticalLocal_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_zero

/-- info: 'Bogomolov.TorusSample.verticalLocal_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_scale

/-- info: 'Bogomolov.TorusSample.verticalLocal_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_block

/-- info: 'Bogomolov.TorusSample.verticalLocal_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_sided

/-- info: 'Bogomolov.TorusSample.verticalLocal_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_diagonal

/-- info: 'Bogomolov.TorusSample.verticalLocal_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_centred

/-- info: 'Bogomolov.TorusSample.verticalLocal_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_skew

/-- info: 'Bogomolov.TorusSample.verticalHessian_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalHessian_axis

/-- info: 'Bogomolov.diagonal_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonal_quadratic

/-- info: 'Bogomolov.diagonal_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonal_positive

/-- info: 'Bogomolov.rational_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rational_image

/-- info: 'Bogomolov.classCombination_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.classCombination_image

/-- info: 'Bogomolov.classCombination_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.classCombination_positive

/-- info: 'Bogomolov.simultaneous_class_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.simultaneous_class_approx

/-- info: 'Bogomolov.arith_biSpace_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_biSpace_map

/-- info: 'Bogomolov.arith_biSpace_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_biSpace_shift

/-- info: 'Bogomolov.arith_section_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_section_aux

/-- info: 'Bogomolov.arith_slice_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_slice_nonzero

/-- info: 'Bogomolov.arith_slice_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_slice_surface

/-- info: 'Bogomolov.arch_rat_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_rat_value

/-- info: 'Bogomolov.finite_int_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finite_int_value

/-- info: 'Bogomolov.finite_span_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finite_span_bound

/-- info: 'Bogomolov.linearReplace_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linearReplace_apply

/-- info: 'Bogomolov.replaceMinors_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replaceMinors_ne

/-- info: 'Bogomolov.linearReplace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linearReplace_bound

/-- info: 'Bogomolov.replaceMinors_local_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replaceMinors_local_finite

/-- info: 'Bogomolov.replaceMinors_local_arch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replaceMinors_local_arch

/-- info: 'Bogomolov.arith_place_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_place_advance

/-- info: 'Bogomolov.lattice_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lattice_height_bound

/-- info: 'Bogomolov.seriesPower_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesPower_prod

/-- info: 'Bogomolov.seriesPower_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesPower_diagonal

/-- info: 'Bogomolov.powerRank_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_hilbert

/-- info: 'Bogomolov.powerRank_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_pos

/-- info: 'Bogomolov.powerRank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_le

/-- info: 'Bogomolov.powerRank_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_curve

/-- info: 'Bogomolov.seriesPower_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesPower_open

/-- info: 'Bogomolov.seriesPower_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesPower_domain

/-- info: 'Bogomolov.powerSlope_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSlope_nonneg

/-- info: 'Bogomolov.powerSlope_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSlope_dense

/-- info: 'Bogomolov.powerSlope_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSlope_bound

/-- info: 'Bogomolov.powerSlope_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSlope_product

/-- info: 'Bogomolov.powerSlope_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSlope_mixed

/-- info: 'Bogomolov.geoTensorDelta_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTensorDelta_mul

/-- info: 'Bogomolov.geoTensorDelta_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTensorDelta_regular

/-- info: 'Bogomolov.geo_proportional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_proportional

/-- info: 'Bogomolov.GeoExtension.map_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.map_eval

/-- info: 'Bogomolov.GeoExtension.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.product

/-- info: 'Bogomolov.GeoExtension.sum_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.sum_diff

/-- info: 'Bogomolov.GeoExtension.over_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.over_const

/-- info: 'Bogomolov.GeoExtension.coords_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.coords_over

/-- info: 'Bogomolov.GeoExtension.coords_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.coords_ne

/-- info: 'Bogomolov.GeoExtension.coords_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.coords_embed

/-- info: 'Bogomolov.QuarticLift.iterForms_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.iterForms_homogeneous

/-- info: 'Bogomolov.QuarticLift.iterForms_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.iterForms_eval

/-- info: 'Bogomolov.QuarticLift.iterForms_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.iterForms_map

/-- info: 'Bogomolov.QuarticLift.stage_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.stage_forms

/-- info: 'Bogomolov.QuarticLift.stage_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.stage_good

/-- info: 'Bogomolov.ProjectiveMetricModel.systems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.systems

/-- info: 'Bogomolov.ProjectiveMetricModel.systems_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.systems_good

/-- info: 'Bogomolov.verticalNorm_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.verticalNorm_one

/-- info: 'Bogomolov.verticalNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.verticalNorm_smul

/-- info: 'Bogomolov.verticalNorm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.verticalNorm_eq_zero

/-- info: 'Bogomolov.verticalNorm_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.verticalNorm_add

/-- info: 'Bogomolov.verticalNorm_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.verticalNorm_tensor

/-- info: 'Bogomolov.metricArchPoint_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricArchPoint_scale

/-- info: 'Bogomolov.archWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archWeight_pos

/-- info: 'Bogomolov.archWeight_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archWeight_sum

/-- info: 'Bogomolov.archMean_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archMean_const

/-- info: 'Bogomolov.archMean_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archMean_bound

/-- info: 'Bogomolov.archMean_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archMean_div

/-- info: 'Bogomolov.QuarticLift.twisted_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.twisted_coord

/-- info: 'Bogomolov.QuarticLift.twist_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.twist_local

/-- info: 'Bogomolov.QuarticLift.twist_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.twist_height

/-- info: 'Bogomolov.QuarticLift.twist_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.twist_scale

/-- info: 'Bogomolov.QuarticLift.twist_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.twist_bound

/-- info: 'Bogomolov.metricCone_unbox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCone_unbox

/-- info: 'Bogomolov.PolarizedModel.sumDiff_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.sumDiff_metric

/-- info: 'Bogomolov.PolarizedModel.metric_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.metric_parallelogram

/-- info: 'Bogomolov.PolarizedModel.green_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.green_square

/-- info: 'Bogomolov.PolarizedModel.local_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.local_parallelogram

/-- info: 'Bogomolov.TorusSample.weightedPair_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.weightedPair_symm

/-- info: 'Bogomolov.TorusSample.weightedPair_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.weightedPair_integrable

/-- info: 'Bogomolov.TorusSample.vertical_fubini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.vertical_fubini

/-- info: 'Bogomolov.TorusSample.verticalIntegral_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalIntegral_nonneg

/-- info: 'Bogomolov.TorusSample.verticalLocal_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_pair

/-- info: 'Bogomolov.TorusSample.verticalLocal_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_symmetry

/-- info: 'Bogomolov.TorusSample.verticalLocal_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_energy

/-- info: 'Bogomolov.TorusSample.verticalLocal_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_nonpos

/-- info: 'Bogomolov.gridValue_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridValue_congr

/-- info: 'Bogomolov.gridValue_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridValue_shift

/-- info: 'Bogomolov.mixedDiff_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_congr

/-- info: 'Bogomolov.mixedDiff_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_restrict

/-- info: 'Bogomolov.mixedLead_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedLead_restrict

/-- info: 'Bogomolov.GridOrder.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.restrict

/-- info: 'Bogomolov.GridOrder.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.linear

/-- info: 'Bogomolov.GridOrder.section_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.section_affine

/-- info: 'Bogomolov.arith_integral_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_integral_rank_le

/-- info: 'Bogomolov.SeriesChart.section_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_independent

/-- info: 'Bogomolov.SeriesChart.section_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_zero

/-- info: 'Bogomolov.SeriesChart.section_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_ne

/-- info: 'Bogomolov.SeriesChart.section_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_add

/-- info: 'Bogomolov.SeriesChart.section_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_smul

/-- info: 'Bogomolov.SeriesChart.section_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_span

/-- info: 'Bogomolov.SeriesChart.section_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_rank

/-- info: 'Bogomolov.section_interpolate_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.section_interpolate_span

/-- info: 'Bogomolov.cone_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cone_evaluation

/-- info: 'Bogomolov.sectionSlope_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSlope_span

/-- info: 'Bogomolov.powerSlope_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSlope_linear

/-- info: 'Bogomolov.ProjectiveExpansion.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.coordinate

/-- info: 'Bogomolov.ProjectiveExpansion.coeff_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.coeff_ne

/-- info: 'Bogomolov.ProjectiveExpansion.series_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.series_le

/-- info: 'Bogomolov.ProjectiveExpansion.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.power

/-- info: 'Bogomolov.ProjectiveExpansion.rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.rank_le

/-- info: 'Bogomolov.ProjectiveExpansion.minor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.minor

/-- info: 'Bogomolov.expansionPower_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.expansionPower_formula

/-- info: 'Bogomolov.expansionPower_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.expansionPower_height

/-- info: 'Bogomolov.ProjectiveExpansion.slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.slope

/-- info: 'Bogomolov.ProjectiveExpansion.small_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.small_le

/-- info: 'Bogomolov.ProjectiveExpansion.maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.maximum

/-- info: 'Bogomolov.ProjectiveExpansion.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.degree

/-- info: 'Bogomolov.ProjectiveExpansion.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.average

/-- info: 'Bogomolov.arith_unit_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_unit_height

/-- info: 'Bogomolov.series_power_prod_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_power_prod_mem

/-- info: 'Bogomolov.linearSeries_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linearSeries_pow

/-- info: 'Bogomolov.linearSeries_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linearSeries_diagonal

/-- info: 'Bogomolov.SeriesSaturated.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesSaturated.power

/-- info: 'Bogomolov.SeriesSaturated.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesSaturated.trans

/-- info: 'Bogomolov.linearSeries_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linearSeries_saturated

/-- info: 'Bogomolov.SeriesSaturated.diagonal_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesSaturated.diagonal_power

/-- info: 'Bogomolov.geoTensorDelta_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTensorDelta_zero

/-- info: 'Bogomolov.geo_tensor_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tensor_integral

/-- info: 'Bogomolov.geo_tensor_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tensor_irreducible

/-- info: 'Bogomolov.GeoExtension.form_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.form_value

/-- info: 'Bogomolov.GeoExtension.form_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.form_zero

/-- info: 'Bogomolov.GeoExtension.representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.representative

/-- info: 'Bogomolov.GeoExtension.coords_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.coords_closed

/-- info: 'Bogomolov.GeoExtension.coords_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.coords_image

/-- info: 'Bogomolov.GeoExtension.separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.separates

/-- info: 'Bogomolov.coordNorm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordNorm_sq_le

/-- info: 'Bogomolov.euclideanLog_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.euclideanLog_error

/-- info: 'Bogomolov.QuarticLift.smoothStage_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.smoothStage_error

/-- info: 'Bogomolov.QuarticLift.smoothStage_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.smoothStage_uniform

/-- info: 'Bogomolov.metric_polynomial_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_polynomial_smooth

/-- info: 'Bogomolov.QuarticLift.smoothStage_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.smoothStage_contDiff

/-- info: 'Bogomolov.ProjectiveMetricModel.archimedean_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.archimedean_approximation

/-- info: 'Bogomolov.alignedEmbedding_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.alignedEmbedding_restrict

/-- info: 'Bogomolov.alignedEmbedding_tower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.alignedEmbedding_tower

/-- info: 'Bogomolov.embeddedPoint_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.embeddedPoint_scale

/-- info: 'Bogomolov.alignedEmbedding_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.alignedEmbedding_point

/-- info: 'Bogomolov.embeddingMean_places' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.embeddingMean_places

/-- info: 'Bogomolov.embedding_extension_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.embedding_extension_count

/-- info: 'Bogomolov.embeddingMean_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.embeddingMean_extension

/-- info: 'Bogomolov.embeddingMean_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.embeddingMean_const

/-- info: 'Bogomolov.embeddingMean_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.embeddingMean_bound

/-- info: 'Bogomolov.metricPointVariation_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPointVariation_extension

/-- info: 'Bogomolov.metricPointVariation_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPointVariation_scale

/-- info: 'Bogomolov.metricPointVariation_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPointVariation_self

/-- info: 'Bogomolov.PolarizedModel.green_addition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.green_addition

/-- info: 'Bogomolov.PolarizedModel.green_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.green_frames

/-- info: 'Bogomolov.TorusSample.verticalLog_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLog_eq

/-- info: 'Bogomolov.vertical_finite_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vertical_finite_zero

/-- info: 'Bogomolov.archVertical_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archVertical_block

/-- info: 'Bogomolov.archVertical_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archVertical_diagonal

/-- info: 'Bogomolov.archVertical_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archVertical_centred

/-- info: 'Bogomolov.archVertical_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archVertical_skew

/-- info: 'Bogomolov.archVertical_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archVertical_energy

/-- info: 'Bogomolov.archVertical_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archVertical_nonpos

/-- info: 'Bogomolov.archVertical_linear_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archVertical_linear_bound

/-- info: 'Bogomolov.archVertical_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archVertical_energy_bound

/-- info: 'Bogomolov.gridTransform_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridTransform_tendsto

/-- info: 'Bogomolov.gridDiff_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridDiff_compose

/-- info: 'Bogomolov.mixedDiff_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_transform

/-- info: 'Bogomolov.mixedDiff_vertical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_vertical

/-- info: 'Bogomolov.GridOrder.vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.vertical

/-- info: 'Bogomolov.gridValue_eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridValue_eventual

/-- info: 'Bogomolov.GridOrder.transform_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.transform_lead

/-- info: 'Bogomolov.GridOrder.transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.transform

/-- info: 'Bogomolov.gridDiff_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridDiff_sub

/-- info: 'Bogomolov.mixedDiff_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_sub

/-- info: 'Bogomolov.rankRemainder_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rankRemainder_top

/-- info: 'Bogomolov.grid_section_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grid_section_right

/-- info: 'Bogomolov.arith_restriction_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_restriction_lead

/-- info: 'Bogomolov.grid_section_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.grid_section_left

/-- info: 'Bogomolov.biSpaceRank_grid_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpaceRank_grid_nonneg

/-- info: 'Bogomolov.surface_rank_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.surface_rank_growth

/-- info: 'Bogomolov.surface_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.surface_pencil

/-- info: 'Bogomolov.surface_index_of_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.surface_index_of_pencil

/-- info: 'Bogomolov.biSpace_surface_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_surface_index

/-- info: 'Bogomolov.binWindow_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.binWindow_step

/-- info: 'Bogomolov.binWindow_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.binWindow_upper

/-- info: 'Bogomolov.binWindow_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.binWindow_lower

/-- info: 'Bogomolov.one_higher_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.one_higher_pos

/-- info: 'Bogomolov.top_diff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.top_diff_pos

/-- info: 'Bogomolov.diff_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diff_unbounded

/-- info: 'Bogomolov.gridRow_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridRow_diff

/-- info: 'Bogomolov.gridColumn_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridColumn_diff

/-- info: 'Bogomolov.arith_layer_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_layer_profile

/-- info: 'Bogomolov.arith_select_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_select_rank

/-- info: 'Bogomolov.SeriesChart.lattice_level_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.lattice_level_member

/-- info: 'Bogomolov.SeriesChart.lattice_level_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.lattice_level_rank

/-- info: 'Bogomolov.SeriesChart.lattice_maximum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.lattice_maximum_bound

/-- info: 'Bogomolov.arith_chart_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_chart_independent

/-- info: 'Bogomolov.arith_chart_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_chart_coefficients

/-- info: 'Bogomolov.arith_chart_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_chart_descent

/-- info: 'Bogomolov.arith_cone_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_cone_field

/-- info: 'Bogomolov.arith_series_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_series_charts

/-- info: 'Bogomolov.arith_rank_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_rank_cost

/-- info: 'Bogomolov.powerRank_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_bounds

/-- info: 'Bogomolov.curveSlope_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveSlope_tendsto

/-- info: 'Bogomolov.powerRank_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_series

/-- info: 'Bogomolov.arith_degree_of_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_degree_of_series

/-- info: 'Bogomolov.SeriesSaturated.diagonal_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesSaturated.diagonal_degree

/-- info: 'Bogomolov.linearSeries_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linearSeries_eval

/-- info: 'Bogomolov.QuarticLift.series_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.series_saturated

/-- info: 'Bogomolov.QuarticLift.orbit_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.orbit_saturated

/-- info: 'Bogomolov.QuarticLift.graph_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.graph_degree

/-- info: 'Bogomolov.geo_primitive_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_primitive_finite

/-- info: 'Bogomolov.geo_tensor_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tensor_primitive

/-- info: 'Bogomolov.geo_tensor_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tensor_unit

/-- info: 'Bogomolov.geo_tensor_domain_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tensor_domain_algebraic

/-- info: 'Bogomolov.geoSplitPoly_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSplitPoly_hom

/-- info: 'Bogomolov.geoSplitPoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSplitPoly_eval

/-- info: 'Bogomolov.geoSplitPoly_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSplitPoly_sum

/-- info: 'Bogomolov.geo_scalar_equations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_scalar_equations

/-- info: 'Bogomolov.geo_scalar_locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_scalar_locus

/-- info: 'Bogomolov.geo_scalar_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_scalar_continuous

/-- info: 'Bogomolov.metric_jensen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_jensen

/-- info: 'Bogomolov.metric_log_submean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_log_submean

/-- info: 'Bogomolov.coordLog_submean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coordLog_submean

/-- info: 'Bogomolov.Trig.torusFunction_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.torusFunction_mk

/-- info: 'Bogomolov.Trig.torusFunction_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.torusFunction_continuous

/-- info: 'Bogomolov.ArchMetricWeight.unit_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.unit_log

/-- info: 'Bogomolov.ArchMetricWeight.unit_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.unit_continuous

/-- info: 'Bogomolov.ArchMetricWeight.square_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.square_bounded

/-- info: 'Bogomolov.ArchMetricWeight.twist_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.twist_continuous

/-- info: 'Bogomolov.ArchMetricWeight.productSection_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.productSection_continuous

/-- info: 'Bogomolov.trigWeight_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.trigWeight_eval

/-- info: 'Bogomolov.trigWeight_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.trigWeight_unit

/-- info: 'Bogomolov.gridDiff_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridDiff_flip

/-- info: 'Bogomolov.mixedDiff_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedDiff_flip

/-- info: 'Bogomolov.arith_swap_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_swap_tendsto

/-- info: 'Bogomolov.GridOrder.flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.flip

/-- info: 'Bogomolov.GridOrder.mixed_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.mixed_flip

/-- info: 'Bogomolov.GridOrder.adjacent_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.adjacent_flip

/-- info: 'Bogomolov.adjacentDegree.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.adjacentDegree.restrict

/-- info: 'Bogomolov.mixedLead_right_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedLead_right_zero

/-- info: 'Bogomolov.biSpaceRank_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpaceRank_zero_right

/-- info: 'Bogomolov.biSpace_index_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_index_step

/-- info: 'Bogomolov.biSpace_index_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_index_induction

/-- info: 'Bogomolov.biSpace_index_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_index_same

/-- info: 'Bogomolov.biSpace_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpace_index

/-- info: 'Bogomolov.latticeMatrix_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticeMatrix_unit

/-- info: 'Bogomolov.latticeCoordinates_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticeCoordinates_apply

/-- info: 'Bogomolov.latticeCoordinates_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticeCoordinates_independent

/-- info: 'Bogomolov.latticeCoordinates_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticeCoordinates_sum

/-- info: 'Bogomolov.latticeCoordinates_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticeCoordinates_evaluate

/-- info: 'Bogomolov.arith_const_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_const_div

/-- info: 'Bogomolov.powerRank_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_limit

/-- info: 'Bogomolov.powerRank_log_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_log_limit

/-- info: 'Bogomolov.curveSlope_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveSlope_nonneg

/-- info: 'Bogomolov.curveSlope_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveSlope_bound

/-- info: 'Bogomolov.curveVolume_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveVolume_tendsto

/-- info: 'Bogomolov.biIdeal_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biIdeal_homogeneous

/-- info: 'Bogomolov.biMap_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biMap_left

/-- info: 'Bogomolov.biMap_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biMap_right

/-- info: 'Bogomolov.biMap_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biMap_ker

/-- info: 'Bogomolov.biMap_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biMap_range

/-- info: 'Bogomolov.biRank_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_flip

/-- info: 'Bogomolov.biHilbert_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biHilbert_rank

/-- info: 'Bogomolov.biRank_numerical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_numerical

/-- info: 'Bogomolov.biRank_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_diagonal

/-- info: 'Bogomolov.biRank_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_ray

/-- info: 'Bogomolov.geo_tensor_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tensor_swap

/-- info: 'Bogomolov.geo_tensor_subalgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tensor_subalgebra

/-- info: 'Bogomolov.geo_tensor_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tensor_geometric

/-- info: 'Bogomolov.geo_reparam_locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_reparam_locus

/-- info: 'Bogomolov.geo_reparam_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_reparam_continuous

/-- info: 'Bogomolov.geo_locus_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_locus_closure

/-- info: 'Bogomolov.GeoExtension.locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.locus

/-- info: 'Bogomolov.GeoExtension.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.continuous

/-- info: 'Bogomolov.GeoExtension.subvar_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.subvar_closed

/-- info: 'Bogomolov.GeoExtension.subvar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.subvar_iff

/-- info: 'Bogomolov.GeoExtension.subvar_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.subvar_preimage

/-- info: 'Bogomolov.GeoExtension.subvar_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.subvar_univ

/-- info: 'Bogomolov.GeoExtension.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.integral

/-- info: 'Bogomolov.GeoExtension.proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.proper

/-- info: 'Bogomolov.GeoExtension.transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.transverse

/-- info: 'Bogomolov.metric_disc_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_disc_polynomial

/-- info: 'Bogomolov.QuarticLift.stage_submean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.stage_submean

/-- info: 'Bogomolov.QuarticLift.green_submean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.green_submean

/-- info: 'Bogomolov.ProjectiveMetricModel.green_submean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.green_submean

/-- info: 'Bogomolov.section_on_polydisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.section_on_polydisc

/-- info: 'Bogomolov.section_powers_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.section_powers_small

/-- info: 'Bogomolov.metric_direction_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_direction_sum

/-- info: 'Bogomolov.metric_direction_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_direction_zero

/-- info: 'Bogomolov.productWeight_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.productWeight_diff

/-- info: 'Bogomolov.productWeight_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.productWeight_deriv

/-- info: 'Bogomolov.productWeight_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.productWeight_hessian

/-- info: 'Bogomolov.TorusSample.tangentHessian_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.tangentHessian_apply

/-- info: 'Bogomolov.TorusSample.verticalHessian_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalHessian_apply

/-- info: 'Bogomolov.GridOrder.perturb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GridOrder.perturb

/-- info: 'Bogomolov.adjacentDegree.gridMixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.adjacentDegree.gridMixed

/-- info: 'Bogomolov.biSpaceRank_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSpaceRank_transform

/-- info: 'Bogomolov.mixedPerturb_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedPerturb_logConcave

/-- info: 'Bogomolov.negativeRank_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_nonneg

/-- info: 'Bogomolov.negativeRank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_le

/-- info: 'Bogomolov.negativeRank_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_eq_zero

/-- info: 'Bogomolov.negativeRank_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_lower

/-- info: 'Bogomolov.PencilRegular.negativeRank_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PencilRegular.negativeRank_cut

/-- info: 'Bogomolov.arith_integer_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_integer_height

/-- info: 'Bogomolov.latticeColumn_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticeColumn_val

/-- info: 'Bogomolov.columnLattice_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.columnLattice_finite

/-- info: 'Bogomolov.SeriesChart.integral_degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.integral_degree_bound

/-- info: 'Bogomolov.latticePoints_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticePoints_rank

/-- info: 'Bogomolov.latticePoints_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticePoints_full

/-- info: 'Bogomolov.arith_lattice_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_lattice_select

/-- info: 'Bogomolov.diagonalSeries_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonalSeries_left

/-- info: 'Bogomolov.diagonalSeries_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonalSeries_right

/-- info: 'Bogomolov.diagonalSeries_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonalSeries_irreducible

/-- info: 'Bogomolov.powerRank_mixed_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_mixed_log

/-- info: 'Bogomolov.curveVolume_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveVolume_mixed

/-- info: 'Bogomolov.curveVolume_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveVolume_index

/-- info: 'Bogomolov.curveVolume_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveVolume_primitive

/-- info: 'Bogomolov.curveVolume_equal_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveVolume_equal_degree

/-- info: 'Bogomolov.powerSlope_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSlope_hilbert

/-- info: 'Bogomolov.cone_small_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cone_small_samples

/-- info: 'Bogomolov.hilbertMean_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbertMean_bounded

/-- info: 'Bogomolov.curveSlope_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveSlope_hilbert

/-- info: 'Bogomolov.arith_power_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_power_step

/-- info: 'Bogomolov.arith_shift_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_shift_growth

/-- info: 'Bogomolov.arith_positive_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_positive_growth

/-- info: 'Bogomolov.arith_difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_difference_bound

/-- info: 'Bogomolov.biSeries_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSeries_add

/-- info: 'Bogomolov.biSeries_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSeries_diagonal

/-- info: 'Bogomolov.biSeries_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSeries_at

/-- info: 'Bogomolov.biSeries_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSeries_finite

/-- info: 'Bogomolov.biSeries_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSeries_open

/-- info: 'Bogomolov.biSeries_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSeries_regular

/-- info: 'Bogomolov.biRank_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_monotone

/-- info: 'Bogomolov.biRank_on_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_on_ray

/-- info: 'Bogomolov.scaledDiagonal_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scaledDiagonal_dimension

/-- info: 'Bogomolov.biRank_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_order

/-- info: 'Bogomolov.scaledDiagonal_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scaledDiagonal_degree

/-- info: 'Bogomolov.biPiece_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biPiece_mul

/-- info: 'Bogomolov.biSaturation_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSaturation_step

/-- info: 'Bogomolov.BiSaturation.pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BiSaturation.pieces

/-- info: 'Bogomolov.BiSaturation.hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BiSaturation.hilbert

/-- info: 'Bogomolov.geoHyperPoint_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoHyperPoint_map

/-- info: 'Bogomolov.geoHyperSection_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoHyperSection_eval

/-- info: 'Bogomolov.geoHyperSection_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoHyperSection_map

/-- info: 'Bogomolov.geoHyperSection_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoHyperSection_value

/-- info: 'Bogomolov.geoGenericSection_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGenericSection_map

/-- info: 'Bogomolov.geo_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_rank_le

/-- info: 'Bogomolov.geo_rank_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_rank_scalar

/-- info: 'Bogomolov.geo_scalar_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_scalar_hilbert

/-- info: 'Bogomolov.GeoExtension.hilbert_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.hilbert_eq

/-- info: 'Bogomolov.GeoExtension.dimension_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.dimension_eq

/-- info: 'Bogomolov.GeoExtension.ambientDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.ambientDim_eq

/-- info: 'Bogomolov.GeoExtension.projectiveDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.projectiveDegree_eq

/-- info: 'Bogomolov.GeoExtension.geomDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.geomDegree_eq

/-- info: 'Bogomolov.GeoExtension.relativeDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.relativeDegree_eq

/-- info: 'Bogomolov.GeoExtension.spanning_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.spanning_tuple

/-- info: 'Bogomolov.geo_germ_locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_locus

/-- info: 'Bogomolov.geo_scalar_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_scalar_closure

/-- info: 'Bogomolov.GeoExtension.germ_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.germ_closure

/-- info: 'Bogomolov.coeffMass_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coeffMass_ordered

/-- info: 'Bogomolov.section_tensor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.section_tensor_bound

/-- info: 'Bogomolov.Trig.direction_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.direction_comm

/-- info: 'Bogomolov.productWeight_hessian_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.productWeight_hessian_symm

/-- info: 'Bogomolov.complexPart_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.complexPart_symm

/-- info: 'Bogomolov.complexPart_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.complexPart_invariant

/-- info: 'Bogomolov.complexPart_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.complexPart_trace

/-- info: 'Bogomolov.complexPart_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.complexPart_slot

/-- info: 'Bogomolov.metricRotation_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricRotation_sq

/-- info: 'Bogomolov.metricRotation_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricRotation_orthogonal

/-- info: 'Bogomolov.TorusSample.verticalDdc_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalDdc_symm

/-- info: 'Bogomolov.TorusSample.verticalDdc_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalDdc_invariant

/-- info: 'Bogomolov.TorusSample.verticalDdc_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalDdc_axis

/-- info: 'Bogomolov.TorusSample.verticalDdc_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalDdc_energy

/-- info: 'Bogomolov.normalizedPerturb_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normalizedPerturb_pos

/-- info: 'Bogomolov.normalizedPerturb_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normalizedPerturb_logConcave

/-- info: 'Bogomolov.normalizedPerturb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normalizedPerturb_eq

/-- info: 'Bogomolov.normalizedPerturb_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normalizedPerturb_limit

/-- info: 'Bogomolov.mixedPower_of_perturb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedPower_of_perturb

/-- info: 'Bogomolov.UpperPencil.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.UpperPencil.restrict

/-- info: 'Bogomolov.UpperPencil.unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.UpperPencil.unbounded

/-- info: 'Bogomolov.UpperPencil.linear_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.UpperPencil.linear_lt

/-- info: 'Bogomolov.negativeRank_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_restrict

/-- info: 'Bogomolov.negativeRank_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_vanish

/-- info: 'Bogomolov.coefficientColumn_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coefficientColumn_expand

/-- info: 'Bogomolov.integralColumns_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integralColumns_span

/-- info: 'Bogomolov.columnLattice_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.columnLattice_rank

/-- info: 'Bogomolov.latticeRows_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticeRows_det

/-- info: 'Bogomolov.latticeRows_arch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticeRows_arch

/-- info: 'Bogomolov.arch_rational_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_rational_sum

/-- info: 'Bogomolov.ConjugateGauge.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConjugateGauge.select

/-- info: 'Bogomolov.series_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_continuous

/-- info: 'Bogomolov.series_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_irreducible

/-- info: 'Bogomolov.seriesPower_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesPower_irreducible

/-- info: 'Bogomolov.series_diagonal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_diagonal_le

/-- info: 'Bogomolov.QuarticLift.orbit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.orbit_le

/-- info: 'Bogomolov.QuarticLift.graph_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.graph_le

/-- info: 'Bogomolov.QuarticLift.graph_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.graph_irreducible

/-- info: 'Bogomolov.QuarticLift.graph_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.graph_ne

/-- info: 'Bogomolov.QuarticLift.graph_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.graph_eventually

/-- info: 'Bogomolov.scale_eval_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scale_eval_span

/-- info: 'Bogomolov.scaledDiagonal_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scaledDiagonal_series

/-- info: 'Bogomolov.scaledDiagonal_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scaledDiagonal_nonzero

/-- info: 'Bogomolov.biEvaluation_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biEvaluation_rank

/-- info: 'Bogomolov.scaledDiagonal_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scaledDiagonal_product

/-- info: 'Bogomolov.biEvaluation_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biEvaluation_scale

/-- info: 'Bogomolov.biHeight_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biHeight_monotone

/-- info: 'Bogomolov.gridValue_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gridValue_nonneg

/-- info: 'Bogomolov.biRank_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_positive

/-- info: 'Bogomolov.mixedLead_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mixedLead_nonneg

/-- info: 'Bogomolov.geoHyperSection_specialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoHyperSection_specialize

/-- info: 'Bogomolov.geoHyperSection_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoHyperSection_nonconstant

/-- info: 'Bogomolov.geoGenericSection_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGenericSection_positive

/-- info: 'Bogomolov.geoHyper_nonconstant_of_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoHyper_nonconstant_of_irreducible

/-- info: 'Bogomolov.geoDilate_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDilate_fst

/-- info: 'Bogomolov.geoDilate_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDilate_snd

/-- info: 'Bogomolov.geoDilate_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDilate_inv

/-- info: 'Bogomolov.geoJet_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoJet_smul

/-- info: 'Bogomolov.geoJet_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoJet_split

/-- info: 'Bogomolov.geoDilate_aeval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDilate_aeval

/-- info: 'Bogomolov.geoDeriv_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDeriv_eval

/-- info: 'Bogomolov.geoAffineTangent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAffineTangent_iff

/-- info: 'Bogomolov.geoAffineTangent_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAffineTangent_jet

/-- info: 'Bogomolov.geoAffineTangent_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAffineTangent_radial

/-- info: 'Bogomolov.velocity_dilate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.velocity_dilate

/-- info: 'Bogomolov.geoTangent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangent_iff

/-- info: 'Bogomolov.geoLie_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLie_iff

/-- info: 'Bogomolov.geoTangent_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangent_univ

/-- info: 'Bogomolov.geoTangent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangent_le

/-- info: 'Bogomolov.transverse_tangent_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.transverse_tangent_sup

/-- info: 'Bogomolov.geo_segre_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_segre_forms

/-- info: 'Bogomolov.geo_segre_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_segre_nonzero

/-- info: 'Bogomolov.geo_segre_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_segre_separates

/-- info: 'Bogomolov.geo_projective_specialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projective_specialize

/-- info: 'Bogomolov.geo_segre_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_segre_eval

/-- info: 'Bogomolov.geo_specialize_segre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_specialize_segre

/-- info: 'Bogomolov.archCone_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archCone_closed

/-- info: 'Bogomolov.arch_coords_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_coords_nonzero

/-- info: 'Bogomolov.arch_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_veronese

/-- info: 'Bogomolov.ArchBound.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchBound.coefficients

/-- info: 'Bogomolov.squareIntersection_trig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareIntersection_trig

/-- info: 'Bogomolov.squareIntersection_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareIntersection_diagonal

/-- info: 'Bogomolov.squareIntersection_centred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareIntersection_centred

/-- info: 'Bogomolov.squareIntersection_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareIntersection_block

/-- info: 'Bogomolov.squareIntersection_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareIntersection_pairings

/-- info: 'Bogomolov.squareIntersection_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareIntersection_energy

/-- info: 'Bogomolov.negativeRank_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_constant

/-- info: 'Bogomolov.negativeRank_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_curve

/-- info: 'Bogomolov.negativeRank_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_induction

/-- info: 'Bogomolov.negativeRank_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_same

/-- info: 'Bogomolov.negativeRank_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_step

/-- info: 'Bogomolov.negativeRank_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_sharp

/-- info: 'Bogomolov.inverseEmbeddings_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.inverseEmbeddings_sum

/-- info: 'Bogomolov.inverseEmbeddings_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.inverseEmbeddings_ne

/-- info: 'Bogomolov.embeddingBasis_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.embeddingBasis_expand

/-- info: 'Bogomolov.conjugateRows_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.conjugateRows_entry

/-- info: 'Bogomolov.conjugateRows_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.conjugateRows_blocks

/-- info: 'Bogomolov.conjugateRows_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.conjugateRows_det

/-- info: 'Bogomolov.embeddingBasis_det_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.embeddingBasis_det_ne

/-- info: 'Bogomolov.latticeEntries_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.latticeEntries_minors

/-- info: 'Bogomolov.conjugateRows_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.conjugateRows_height

/-- info: 'Bogomolov.conjugateRows_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.conjugateRows_bound

/-- info: 'Bogomolov.gaugeSlope_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaugeSlope_exp

/-- info: 'Bogomolov.gaugeSlope_combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaugeSlope_combine

/-- info: 'Bogomolov.ConjugateGauge.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConjugateGauge.independent

/-- info: 'Bogomolov.arith_dilation_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_dilation_limit

/-- info: 'Bogomolov.seriesPower_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesPower_flatten

/-- info: 'Bogomolov.ProjectiveExpansion.graded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.graded

/-- info: 'Bogomolov.ProjectiveExpansion.curveSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.curveSlope

/-- info: 'Bogomolov.curveSlope_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveSlope_add

/-- info: 'Bogomolov.curveSlope_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveSlope_transfer

/-- info: 'Bogomolov.RationalSeries.multiply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RationalSeries.multiply

/-- info: 'Bogomolov.RationalSeries.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RationalSeries.power

/-- info: 'Bogomolov.RationalSeries.biPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RationalSeries.biPower

/-- info: 'Bogomolov.RationalSeries.not_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RationalSeries.not_zero

/-- info: 'Bogomolov.RationalSeries.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RationalSeries.rank

/-- info: 'Bogomolov.biRank_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_left

/-- info: 'Bogomolov.biRank_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_right

/-- info: 'Bogomolov.diagonalSeries_dim_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonalSeries_dim_left

/-- info: 'Bogomolov.RationalSeries.dimension_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RationalSeries.dimension_eq

/-- info: 'Bogomolov.arith_parallel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_parallel_le

/-- info: 'Bogomolov.arith_grid_slice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_grid_slice

/-- info: 'Bogomolov.RationalSeries.left_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RationalSeries.left_lead

/-- info: 'Bogomolov.arith_grid_slice_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_grid_slice_right

/-- info: 'Bogomolov.diagonalSeries_swap_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonalSeries_swap_continuous

/-- info: 'Bogomolov.diagonalSeries_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonalSeries_swap

/-- info: 'Bogomolov.diagonalSeries_swap_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonalSeries_swap_dim

/-- info: 'Bogomolov.RationalSeries.right_lead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RationalSeries.right_lead

/-- info: 'Bogomolov.geo_domain_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_domain_cover

/-- info: 'Bogomolov.geo_cover_fractions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cover_fractions

/-- info: 'Bogomolov.geo_domain_cover_away' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_domain_cover_away

/-- info: 'Bogomolov.normJet_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normJet_radial

/-- info: 'Bogomolov.geoJet_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoJet_radial

/-- info: 'Bogomolov.normJet_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normJet_const

/-- info: 'Bogomolov.GeoMap.jet_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.jet_fixed

/-- info: 'Bogomolov.GeoMap.normJet_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.normJet_zero

/-- info: 'Bogomolov.geo_velocity_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_velocity_zero

/-- info: 'Bogomolov.geoInvariant_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoInvariant_radial

/-- info: 'Bogomolov.geoInvariant_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoInvariant_ker

/-- info: 'Bogomolov.geoTangent_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangent_rank

/-- info: 'Bogomolov.geo_chart_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_chart_finite

/-- info: 'Bogomolov.geo_dense_projection_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_dense_projection_chart

/-- info: 'Bogomolov.geo_projection_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_dimension

/-- info: 'Bogomolov.arch_product_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_product_polynomial

/-- info: 'Bogomolov.arith_arch_norm_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_arch_norm_outer

/-- info: 'Bogomolov.arith_outer_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_outer_scale

/-- info: 'Bogomolov.arith_outer_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_outer_map

/-- info: 'Bogomolov.archBound_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archBound_product

/-- info: 'Bogomolov.TorusSample.frameRotation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.frameRotation_apply

/-- info: 'Bogomolov.TorusSample.frameRotation_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.frameRotation_orthogonal

/-- info: 'Bogomolov.TorusSample.frameRotation_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.frameRotation_sq

/-- info: 'Bogomolov.TorusSample.verticalDdc_energy_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalDdc_energy_ae

/-- info: 'Bogomolov.archVertical_ddc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archVertical_ddc

/-- info: 'Bogomolov.binomial_top_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.binomial_top_difference

/-- info: 'Bogomolov.positive_binomial_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.positive_binomial_remainder

/-- info: 'Bogomolov.negativeRank_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.negativeRank_positive

/-- info: 'Bogomolov.series_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_multiplier

/-- info: 'Bogomolov.siegelConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.siegelConstant_nonneg

/-- info: 'Bogomolov.SeriesChart.siegel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.siegel

/-- info: 'Bogomolov.SeriesChart.average_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.average_estimate

/-- info: 'Bogomolov.arch_minor_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_minor_map

/-- info: 'Bogomolov.archChartDet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archChartDet_eq

/-- info: 'Bogomolov.archChartDet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archChartDet_le

/-- info: 'Bogomolov.archChartDet_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archChartDet_pos

/-- info: 'Bogomolov.archChartDet_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archChartDet_column

/-- info: 'Bogomolov.arch_det_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_det_uniform

/-- info: 'Bogomolov.QuarticLift.padded_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.padded_transition

/-- info: 'Bogomolov.QuarticLift.padded_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.padded_ne

/-- info: 'Bogomolov.QuarticLift.padded_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.padded_irreducible

/-- info: 'Bogomolov.QuarticLift.padded_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.padded_series

/-- info: 'Bogomolov.QuarticLift.padded_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.padded_power

/-- info: 'Bogomolov.QuarticLift.cost_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.cost_nonneg

/-- info: 'Bogomolov.QuarticLift.padded_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.padded_slope

/-- info: 'Bogomolov.QuarticLift.graph_step_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.graph_step_slope

/-- info: 'Bogomolov.CoordinateFold.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.CoordinateFold.interpolate

/-- info: 'Bogomolov.CoordinateFold.minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.CoordinateFold.minors

/-- info: 'Bogomolov.arith_outer_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_outer_nonzero

/-- info: 'Bogomolov.CoordinateFold.slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.CoordinateFold.slope

/-- info: 'Bogomolov.arith_fold_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_fold_veronese

/-- info: 'Bogomolov.smallSeries_power_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.smallSeries_power_product

/-- info: 'Bogomolov.diagonal_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonal_nonzero

/-- info: 'Bogomolov.projectiveMixed_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMixed_nonneg

/-- info: 'Bogomolov.projectiveMixed_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMixed_left

/-- info: 'Bogomolov.projectiveMixed_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMixed_right

/-- info: 'Bogomolov.diagonalSeries_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.diagonalSeries_degree

/-- info: 'Bogomolov.scaledDiagonal_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scaledDiagonal_formula

/-- info: 'Bogomolov.curve_degree_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curve_degree_add

/-- info: 'Bogomolov.surface_degree_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.surface_degree_add

/-- info: 'Bogomolov.scaledDiagonal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scaledDiagonal_bound

/-- info: 'Bogomolov.linearSeries_multiplicative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linearSeries_multiplicative

/-- info: 'Bogomolov.monomialColumns_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.monomialColumns_span

/-- info: 'Bogomolov.finite_projection_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finite_projection_blocks

/-- info: 'Bogomolov.RegularSeries.rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.rational

/-- info: 'Bogomolov.RegularSeries.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.refl

/-- info: 'Bogomolov.RegularSeries.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.diagonal

/-- info: 'Bogomolov.RegularSeries.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.power

/-- info: 'Bogomolov.RegularSeries.pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.pad

/-- info: 'Bogomolov.RegularSeries.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.continuous

/-- info: 'Bogomolov.RegularSeries.irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.irreducible

/-- info: 'Bogomolov.RegularSeries.diagonal_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.diagonal_dimension

/-- info: 'Bogomolov.geoSlopeSection_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSlopeSection_first

/-- info: 'Bogomolov.geoSlopeSection_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSlopeSection_map

/-- info: 'Bogomolov.geoSlopeSection_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSlopeSection_second

/-- info: 'Bogomolov.geo_incidence_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_incidence_correct

/-- info: 'Bogomolov.geoVars_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoVars_hom

/-- info: 'Bogomolov.geoVars_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoVars_not_mem

/-- info: 'Bogomolov.geoVars_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoVars_pos

/-- info: 'Bogomolov.geoVars_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoVars_dim

/-- info: 'Bogomolov.geo_full_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_full_dim

/-- info: 'Bogomolov.geoCoord_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCoord_eval

/-- info: 'Bogomolov.geo_projection_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_ideal

/-- info: 'Bogomolov.geo_projection_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_hilbert

/-- info: 'Bogomolov.geoCoord_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCoord_card_le

/-- info: 'Bogomolov.geoDeriv_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDeriv_add

/-- info: 'Bogomolov.geoDeriv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDeriv_smul

/-- info: 'Bogomolov.geoDeriv_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDeriv_mul

/-- info: 'Bogomolov.geoDeriv_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDeriv_X

/-- info: 'Bogomolov.geoDeriv_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDeriv_C

/-- info: 'Bogomolov.geoAffineTangent_coannihilator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAffineTangent_coannihilator

/-- info: 'Bogomolov.geo_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_normal

/-- info: 'Bogomolov.geo_projection_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_pivot

/-- info: 'Bogomolov.geoLinearForm_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLinearForm_eval

/-- info: 'Bogomolov.geoLinearForm_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLinearForm_deriv

/-- info: 'Bogomolov.geo_normal_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_normal_exists

/-- info: 'Bogomolov.TorusSample.derivative_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.derivative_expansion

/-- info: 'Bogomolov.TorusSample.derivative_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.derivative_integrable

/-- info: 'Bogomolov.TorusSample.weightedDerivative_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.weightedDerivative_integrable

/-- info: 'Bogomolov.TorusSample.derivative_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.derivative_integral

/-- info: 'Bogomolov.TorusSample.derivative_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.derivative_product

/-- info: 'Bogomolov.TorusSample.moment_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.moment_skew

/-- info: 'Bogomolov.TorusSample.moment_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.moment_zero

/-- info: 'Bogomolov.TorusSample.projectedDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.projectedDerivative

/-- info: 'Bogomolov.TorusSample.rotatedDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.rotatedDerivative

/-- info: 'Bogomolov.metric_volume_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_volume_symm

/-- info: 'Bogomolov.metric_mixed_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_mixed_symm

/-- info: 'Bogomolov.TorusSample.verticalLocal_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalLocal_symm

/-- info: 'Bogomolov.archVertical_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archVertical_symm

/-- info: 'Bogomolov.TorusSample.diagonal_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.diagonal_constant

/-- info: 'Bogomolov.squareGeometric_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareGeometric_symm

/-- info: 'Bogomolov.squareGeometric_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareGeometric_skew

/-- info: 'Bogomolov.squareGeometric_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareGeometric_mixed

/-- info: 'Bogomolov.squareGeometric_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareGeometric_block

/-- info: 'Bogomolov.squareGeometric_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareGeometric_diagonal

/-- info: 'Bogomolov.arith_numerical_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_numerical_bound

/-- info: 'Bogomolov.arith_log_rank_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_log_rank_tendsto

/-- info: 'Bogomolov.arith_uniform_siegel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_uniform_siegel

/-- info: 'Bogomolov.arith_hilbert_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_hilbert_error

/-- info: 'Bogomolov.arith_hilbert_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_hilbert_curve

/-- info: 'Bogomolov.archColumnBound_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archColumnBound_one

/-- info: 'Bogomolov.archColumnBound_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archColumnBound_ge

/-- info: 'Bogomolov.lattice_embeddings_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lattice_embeddings_det

/-- info: 'Bogomolov.arch_pivot_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_pivot_factor

/-- info: 'Bogomolov.arch_lattice_minor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_lattice_minor_bound

/-- info: 'Bogomolov.lattice_basis_minor_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.lattice_basis_minor_exists

/-- info: 'Bogomolov.arch_lattice_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_lattice_log

/-- info: 'Bogomolov.arch_lattice_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arch_lattice_height

/-- info: 'Bogomolov.equalProjective.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.symm

/-- info: 'Bogomolov.equalProjective.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.continuous

/-- info: 'Bogomolov.equalProjective.topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.topology

/-- info: 'Bogomolov.equalProjective.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.power

/-- info: 'Bogomolov.equalProjective.span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.span

/-- info: 'Bogomolov.equalProjective.hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.hilbert

/-- info: 'Bogomolov.equalProjective.dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.dimension

/-- info: 'Bogomolov.equalProjective.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.degree

/-- info: 'Bogomolov.arithRank_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithRank_pos

/-- info: 'Bogomolov.seriesDomain_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesDomain_scalar

/-- info: 'Bogomolov.equalProjective.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.average

/-- info: 'Bogomolov.equalProjective.slope_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.slope_le

/-- info: 'Bogomolov.equalProjective.slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.slope

/-- info: 'Bogomolov.vanishOpenIdeal_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanishOpenIdeal_proper

/-- info: 'Bogomolov.vanishOpenIdeal_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.vanishOpenIdeal_regular

/-- info: 'Bogomolov.biRank_in_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_in_field

/-- info: 'Bogomolov.biRank_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_index

/-- info: 'Bogomolov.projectiveMixed_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMixed_logConcave

/-- info: 'Bogomolov.degreePolynomial_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.degreePolynomial_le

/-- info: 'Bogomolov.degreePolynomial_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.degreePolynomial_coeff

/-- info: 'Bogomolov.sectionProjectiveDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionProjectiveDegree_eq

/-- info: 'Bogomolov.degreePolynomial_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.degreePolynomial_positive

/-- info: 'Bogomolov.RegularSeries.degreePolynomial_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.degreePolynomial_eval

/-- info: 'Bogomolov.geoRoot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRoot_spec

/-- info: 'Bogomolov.geoRoot_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRoot_domain

/-- info: 'Bogomolov.geoRoot_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRoot_nontrivial

/-- info: 'Bogomolov.geoRoot_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRoot_map

/-- info: 'Bogomolov.geoRoot_specialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRoot_specialize

/-- info: 'Bogomolov.geoRoot_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRoot_ext

/-- info: 'Bogomolov.geo_scalar_algHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_scalar_algHom

/-- info: 'Bogomolov.geo_independent_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_independent_lift

/-- info: 'Bogomolov.geoCoord_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCoord_adjoin

/-- info: 'Bogomolov.geoCoord_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCoord_basis

/-- info: 'Bogomolov.geo_cone_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cone_zero

/-- info: 'Bogomolov.geo_cone_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cone_independent

/-- info: 'Bogomolov.geo_cone_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cone_basis

/-- info: 'Bogomolov.geo_directional_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_directional_polynomial

/-- info: 'Bogomolov.geoDirectional_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDirectional_eval

/-- info: 'Bogomolov.geoJac_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoJac_eval

/-- info: 'Bogomolov.GeoNormal.jac_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.jac_eval

/-- info: 'Bogomolov.GeoNormal.jac_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.jac_initial

/-- info: 'Bogomolov.GeoNormal.liftField_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.liftField_eval

/-- info: 'Bogomolov.GeoNormal.liftField_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.liftField_direction

/-- info: 'Bogomolov.GeoNormal.liftDeriv_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.liftDeriv_eval

/-- info: 'Bogomolov.GeoNormal.jac_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.jac_injective

/-- info: 'Bogomolov.GeoNormal.tangent_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.tangent_range

/-- info: 'Bogomolov.metric_off_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_off_contraction

/-- info: 'Bogomolov.TorusSample.row_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.row_contraction

/-- info: 'Bogomolov.TorusSample.rotatedCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.rotatedCross

/-- info: 'Bogomolov.TorusSample.verticalDdc_offBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalDdc_offBlock

/-- info: 'Bogomolov.TorusSample.verticalDdc_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalDdc_off

/-- info: 'Bogomolov.metricTestClass_of_trig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTestClass_of_trig

/-- info: 'Bogomolov.firstVariation_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.firstVariation_symm

/-- info: 'Bogomolov.secondVariation_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.secondVariation_symm

/-- info: 'Bogomolov.thirdVariation_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.thirdVariation_symm

/-- info: 'Bogomolov.thirdVariation_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.thirdVariation_swap

/-- info: 'Bogomolov.firstVariation_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.firstVariation_diagonal

/-- info: 'Bogomolov.firstVariation_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.firstVariation_block

/-- info: 'Bogomolov.secondVariation_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.secondVariation_energy

/-- info: 'Bogomolov.squareArithValue_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareArithValue_symm

/-- info: 'Bogomolov.squareArithValue_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareArithValue_swap

/-- info: 'Bogomolov.squareMetricExtension_geo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareMetricExtension_geo

/-- info: 'Bogomolov.squareMetricExtension_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareMetricExtension_horizontal

/-- info: 'Bogomolov.squareMetricExtension_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareMetricExtension_trivial

/-- info: 'Bogomolov.squareMetricExtension_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareMetricExtension_first

/-- info: 'Bogomolov.squareMetricExtension_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareMetricExtension_second

/-- info: 'Bogomolov.squareMetricExtension_nef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareMetricExtension_nef

/-- info: 'Bogomolov.squareMetricExtension_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareMetricExtension_plus

/-- info: 'Bogomolov.squareMetricExtension_minus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareMetricExtension_minus

/-- info: 'Bogomolov.weightedSiegelConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weightedSiegelConstant_nonneg

/-- info: 'Bogomolov.weighted_siegel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weighted_siegel

/-- info: 'Bogomolov.SeriesChart.weighted_siegel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.weighted_siegel

/-- info: 'Bogomolov.arith_one_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_one_sided

/-- info: 'Bogomolov.arith_restrict_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_restrict_continuous

/-- info: 'Bogomolov.arith_restrict_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_restrict_integral

/-- info: 'Bogomolov.arith_restrict_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_restrict_hilbert

/-- info: 'Bogomolov.QuarticLift.projective_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.projective_graph

/-- info: 'Bogomolov.KummerPresentation.graph_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.graph_degree

/-- info: 'Bogomolov.KummerPresentation.graph_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.graph_integral

/-- info: 'Bogomolov.KummerPresentation.curve_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.curve_limit

/-- info: 'Bogomolov.projectiveMixed_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMixed_power

/-- info: 'Bogomolov.projectiveMixed_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMixed_majorant

/-- info: 'Bogomolov.projectiveMixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMixed_bound

/-- info: 'Bogomolov.projectiveMixed_rational_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMixed_rational_bound

/-- info: 'Bogomolov.arith_homogeneous_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_homogeneous_rank

/-- info: 'Bogomolov.linearSeries_replication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linearSeries_replication

/-- info: 'Bogomolov.geo_point_pair_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_point_pair_domain

/-- info: 'Bogomolov.geo_free_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_free_lifts

/-- info: 'Bogomolov.geo_simple_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_simple_relation

/-- info: 'Bogomolov.geo_poly_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_poly_chain

/-- info: 'Bogomolov.geo_hom_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_hom_unique

/-- info: 'Bogomolov.TorusSample.momentKernel_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.momentKernel_integrable

/-- info: 'Bogomolov.TorusSample.momentKernel_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.momentKernel_integral

/-- info: 'Bogomolov.TorusSample.momentKernel_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.momentKernel_skew

/-- info: 'Bogomolov.TorusSample.vertical_off_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.vertical_off_integral

/-- info: 'Bogomolov.TorusSample.vertical_off_dirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.vertical_off_dirichlet

/-- info: 'Bogomolov.TorusSample.vertical_off_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.vertical_off_symm

/-- info: 'Bogomolov.TorusSample.vertical_off_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.vertical_off_self

/-- info: 'Bogomolov.squareMetricCovariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareMetricCovariance

/-- info: 'Bogomolov.arith_dense_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_dense_transfer

/-- info: 'Bogomolov.KummerPresentation.curveGraph_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.curveGraph_continuous

/-- info: 'Bogomolov.KummerPresentation.curveGraph_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.curveGraph_height

/-- info: 'Bogomolov.KummerPresentation.curveGraph_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.curveGraph_nonzero

/-- info: 'Bogomolov.KummerPresentation.graph_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.graph_threshold

/-- info: 'Bogomolov.PolarizedModel.curve_fundamental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.curve_fundamental

/-- info: 'Bogomolov.PolarizedModel.curve_volume_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.curve_volume_bound

/-- info: 'Bogomolov.arith_leading_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_leading_vanish

/-- info: 'Bogomolov.arith_leading_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_leading_block

/-- info: 'Bogomolov.projective_block_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projective_block_degree

/-- info: 'Bogomolov.SeriesSaturated.projection_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesSaturated.projection_degree

/-- info: 'Bogomolov.KummerPresentation.doubled_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.doubled_degree

/-- info: 'Bogomolov.sparseProjection_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sparseProjection_exact

/-- info: 'Bogomolov.sliceProjection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sliceProjection_apply

/-- info: 'Bogomolov.sliceProjection_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sliceProjection_image

/-- info: 'Bogomolov.arith_cut_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_cut_hilbert

/-- info: 'Bogomolov.arith_cut_grass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_cut_grass

/-- info: 'Bogomolov.projectiveMixed_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMixed_add

/-- info: 'Bogomolov.projectivePencil_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectivePencil_estimate

/-- info: 'Bogomolov.projectivePencil_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectivePencil_realization

/-- info: 'Bogomolov.arith_max_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_max_linear

/-- info: 'Bogomolov.series_strictLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_strictLevels

/-- info: 'Bogomolov.series_weakLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_weakLevels

/-- info: 'Bogomolov.replication_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replication_threshold

/-- info: 'Bogomolov.replication_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.replication_degree

/-- info: 'Bogomolov.geo_generic_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_coefficients

/-- info: 'Bogomolov.geo_generic_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_eval

/-- info: 'Bogomolov.geo_generic_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_lift

/-- info: 'Bogomolov.geo_generic_lift_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_lift_pair

/-- info: 'Bogomolov.geoDualEval_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDualEval_fst

/-- info: 'Bogomolov.geoDualEval_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDualEval_snd

/-- info: 'Bogomolov.geoDualEval_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDualEval_X

/-- info: 'Bogomolov.geoDualEval_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDualEval_C

/-- info: 'Bogomolov.geo_generic_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_zero

/-- info: 'Bogomolov.geo_generic_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_injective

/-- info: 'Bogomolov.metric_bessel_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_bessel_pair

/-- info: 'Bogomolov.metric_cauchy_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_cauchy_pairs

/-- info: 'Bogomolov.TorusSample.rotation_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.rotation_pairing

/-- info: 'Bogomolov.TorusSample.frameDot_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.frameDot_bound

/-- info: 'Bogomolov.TorusSample.frameCross_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.frameCross_bound

/-- info: 'Bogomolov.series_reindex_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_reindex_le

/-- info: 'Bogomolov.series_reindex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_reindex_eq

/-- info: 'Bogomolov.CurveSeries.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.CurveSeries.reindex

/-- info: 'Bogomolov.CurveSeries.volume_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.CurveSeries.volume_reindex

/-- info: 'Bogomolov.QuarticLift.sample_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.sample_graph

/-- info: 'Bogomolov.KummerPresentation.sample_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.sample_series

/-- info: 'Bogomolov.KummerPresentation.sample_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.sample_nonzero

/-- info: 'Bogomolov.KummerPresentation.sample_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.sample_limit

/-- info: 'Bogomolov.KummerPresentation.sample_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.sample_nonneg

/-- info: 'Bogomolov.KummerPresentation.sample_volume_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.sample_volume_limit

/-- info: 'Bogomolov.arith_spectral_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_spectral_trace

/-- info: 'Bogomolov.arith_power_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_power_limit

/-- info: 'Bogomolov.projectivePencil_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectivePencil_limit

/-- info: 'Bogomolov.ProjectiveExpansion.block_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.block_rank

/-- info: 'Bogomolov.ProjectiveExpansion.block_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.block_degree

/-- info: 'Bogomolov.powerRank_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_asymptotic

/-- info: 'Bogomolov.powerRank_leading_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_leading_pos

/-- info: 'Bogomolov.seriesDegree_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesDegree_bounded

/-- info: 'Bogomolov.seriesDegree_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesDegree_error

/-- info: 'Bogomolov.seriesDegree_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesDegree_tendsto

/-- info: 'Bogomolov.projected_power_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projected_power_limit

/-- info: 'Bogomolov.hilbertMean_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbertMean_tendsto

/-- info: 'Bogomolov.projectiveVolume_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveVolume_formula

/-- info: 'Bogomolov.powerSlope_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSlope_tendsto

/-- info: 'Bogomolov.geo_hyper_transcendental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_hyper_transcendental

/-- info: 'Bogomolov.geo_generic_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_domain

/-- info: 'Bogomolov.JetSection.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.affine

/-- info: 'Bogomolov.geo_generic_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_surjective

/-- info: 'Bogomolov.geo_generic_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_rank

/-- info: 'Bogomolov.TorusSample.dirichletForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.dirichletForm_apply

/-- info: 'Bogomolov.TorusSample.dirichletForm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.dirichletForm_nonneg

/-- info: 'Bogomolov.curve_power_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curve_power_series

/-- info: 'Bogomolov.arith_average_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_average_reindex

/-- info: 'Bogomolov.curveSlope_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveSlope_power

/-- info: 'Bogomolov.curveVolume_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveVolume_power

/-- info: 'Bogomolov.seriesPower_two_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesPower_two_swap

/-- info: 'Bogomolov.CurveSeries.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.CurveSeries.diagonal

/-- info: 'Bogomolov.curveVolume_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveVolume_diagonal

/-- info: 'Bogomolov.ProjectiveFlag.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.integral

/-- info: 'Bogomolov.ProjectiveFlag.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.subset

/-- info: 'Bogomolov.ProjectiveFlag.pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.pos

/-- info: 'Bogomolov.ProjectiveFlag.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.degree

/-- info: 'Bogomolov.ProjectiveFlag.curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.curve

/-- info: 'Bogomolov.sampleGraph_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sampleGraph_swap

/-- info: 'Bogomolov.sample_stage_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sample_stage_index

/-- info: 'Bogomolov.sample_mixed_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sample_mixed_lower

/-- info: 'Bogomolov.sample_volume_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sample_volume_index

/-- info: 'Bogomolov.sample_volume_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sample_volume_primitive

/-- info: 'Bogomolov.sampleMixed_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sampleMixed_nonneg

/-- info: 'Bogomolov.arith_sup_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_sup_power

/-- info: 'Bogomolov.arith_affine_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_affine_upper

/-- info: 'Bogomolov.PowerSmall.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PowerSmall.mono

/-- info: 'Bogomolov.powerSmall_of_eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSmall_of_eventual

/-- info: 'Bogomolov.PowerSmall.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PowerSmall.subset

/-- info: 'Bogomolov.PowerSmall.sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PowerSmall.sup

/-- info: 'Bogomolov.powerSmall_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSmall_span

/-- info: 'Bogomolov.powerRank_shift_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerRank_shift_limit

/-- info: 'Bogomolov.arith_affine_dilation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_affine_dilation

/-- info: 'Bogomolov.expansionCost_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.expansionCost_tendsto

/-- info: 'Bogomolov.ProjectiveExpansion.block_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.block_slope

/-- info: 'Bogomolov.projectiveMean_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMean_nonneg

/-- info: 'Bogomolov.ProjectiveExpansion.mean_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.mean_bound

/-- info: 'Bogomolov.arith_locus_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_locus_asymptotic

/-- info: 'Bogomolov.locusVolume_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.locusVolume_formula

/-- info: 'Bogomolov.pieceHeight_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pieceHeight_tendsto

/-- info: 'Bogomolov.arith_cut_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_cut_volume

/-- info: 'Bogomolov.geo_tensor_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tensor_retract

/-- info: 'Bogomolov.geo_scalar_fraction_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_scalar_fraction_lift

/-- info: 'Bogomolov.geo_solution_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_solution_fraction

/-- info: 'Bogomolov.geo_scaled_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_scaled_point

/-- info: 'Bogomolov.geo_affine_scale_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_affine_scale_le

/-- info: 'Bogomolov.geo_affine_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_affine_scale

/-- info: 'Bogomolov.geo_regular_meets_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_regular_meets_dense

/-- info: 'Bogomolov.geoRegularOpen_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRegularOpen_subset

/-- info: 'Bogomolov.geoRegularOpen_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRegularOpen_dense

/-- info: 'Bogomolov.geoLie_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLie_rank

/-- info: 'Bogomolov.geo_ambient_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_ambient_regular

/-- info: 'Bogomolov.geoTangent_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangent_regular

/-- info: 'Bogomolov.geo_regular_tangent_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_regular_tangent_sup

/-- info: 'Bogomolov.TorusSample.testGradient_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.testGradient_fst

/-- info: 'Bogomolov.TorusSample.testGradient_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.testGradient_snd

/-- info: 'Bogomolov.TorusSample.offDirichlet_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.offDirichlet_test

/-- info: 'Bogomolov.TorusSample.diagonalDirichlet_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.diagonalDirichlet_test

/-- info: 'Bogomolov.TorusSample.axisKernel_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.axisKernel_integrable

/-- info: 'Bogomolov.TorusSample.signedKernel_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.signedKernel_expansion

/-- info: 'Bogomolov.TorusSample.signedKernel_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.signedKernel_integrable

/-- info: 'Bogomolov.TorusSample.axisDirichlet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.axisDirichlet

/-- info: 'Bogomolov.TorusSample.verticalSigned_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.verticalSigned_integral

/-- info: 'Bogomolov.curveDifference_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveDifference_le

/-- info: 'Bogomolov.curveDifference_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curveDifference_nonpos

/-- info: 'Bogomolov.arith_limit_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_limit_control

/-- info: 'Bogomolov.CurveRestriction.estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.CurveRestriction.estimate

/-- info: 'Bogomolov.curve_restriction_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.curve_restriction_limit

/-- info: 'Bogomolov.TripleForm.index_of_curve_restrictions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TripleForm.index_of_curve_restrictions

/-- info: 'Bogomolov.planeIntersection_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.planeIntersection_square

/-- info: 'Bogomolov.planeIntersection_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.planeIntersection_basis

/-- info: 'Bogomolov.samplePairing_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.samplePairing_sum

/-- info: 'Bogomolov.samplePairing_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.samplePairing_index

/-- info: 'Bogomolov.samplePairing_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.samplePairing_positive

/-- info: 'Bogomolov.samplePairing_square_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.samplePairing_square_index

/-- info: 'Bogomolov.integralSections_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integralSections_mul

/-- info: 'Bogomolov.integralSections_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integralSections_reindex

/-- info: 'Bogomolov.integralSections_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integralSections_power

/-- info: 'Bogomolov.integralSections_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integralSections_linear

/-- info: 'Bogomolov.SeriesChart.section_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_zsmul

/-- info: 'Bogomolov.SeriesChart.section_integralColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_integralColumn

/-- info: 'Bogomolov.SeriesChart.section_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.section_integral

/-- info: 'Bogomolov.SeriesChart.integral_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.integral_lift

/-- info: 'Bogomolov.arith_hopf_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_hopf_power

/-- info: 'Bogomolov.PowerSmall.maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PowerSmall.maximum

/-- info: 'Bogomolov.PowerSmall.of_sup_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PowerSmall.of_sup_rank

/-- info: 'Bogomolov.QuarticLift.projective_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.projective_orbit

/-- info: 'Bogomolov.KummerPresentation.doubled_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.doubled_integral

/-- info: 'Bogomolov.equalProjective.hilbertMean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.hilbertMean_eq

/-- info: 'Bogomolov.equalProjective.mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.mean

/-- info: 'Bogomolov.QuarticLift.step_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.step_mean

/-- info: 'Bogomolov.KummerPresentation.arithmeticMean_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.arithmeticMean_limit

/-- info: 'Bogomolov.KummerPresentation.upperHilbert_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.upperHilbert_limit

/-- info: 'Bogomolov.KummerPresentation.upperHilbert_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.upperHilbert_nonneg

/-- info: 'Bogomolov.geo_generic_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_tensor

/-- info: 'Bogomolov.geo_slice_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_slice_rank

/-- info: 'Bogomolov.geo_coord_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_coord_norm

/-- info: 'Bogomolov.geo_coordinate_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_coordinate_control

/-- info: 'Bogomolov.geo_affine_slice_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_affine_slice_rank

/-- info: 'Bogomolov.geoLiePlane_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLiePlane_map

/-- info: 'Bogomolov.geoPlane_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPlane_iff

/-- info: 'Bogomolov.geo_real_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_real_double

/-- info: 'Bogomolov.geoLie_real_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLie_real_rank

/-- info: 'Bogomolov.geoPlane_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPlane_rank

/-- info: 'Bogomolov.geoPlane_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPlane_sup

/-- info: 'Bogomolov.geoPlane_avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPlane_avoids

/-- info: 'Bogomolov.geoMap_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoMap_continuous

/-- info: 'Bogomolov.geo_power_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_power_continuous

/-- info: 'Bogomolov.JetSection.speed_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.JetSection.speed_power

/-- info: 'Bogomolov.geo_dense_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_dense_open

/-- info: 'Bogomolov.geo_power_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_power_dense

/-- info: 'Bogomolov.GeoNormal.stable_of_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.stable_of_rank

/-- info: 'Bogomolov.geo_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_stable

/-- info: 'Bogomolov.TorusSample.signedKernel_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.signedKernel_sum

/-- info: 'Bogomolov.TorusSample.signedKernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.signedKernel_nonneg

/-- info: 'Bogomolov.TorusSample.vertical_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.vertical_index

/-- info: 'Bogomolov.series_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_pull

/-- info: 'Bogomolov.RegularSeries.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.pull

/-- info: 'Bogomolov.NonconstantSeries.dimension_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.NonconstantSeries.dimension_pos

/-- info: 'Bogomolov.RegularSeries.dimension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.dimension_le

/-- info: 'Bogomolov.RegularSeries.curve_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.curve_image

/-- info: 'Bogomolov.RegularSeries.curve_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.curve_joint

/-- info: 'Bogomolov.sampleVolume_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sampleVolume_diagonal

/-- info: 'Bogomolov.sampleMixed_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sampleMixed_diagonal

/-- info: 'Bogomolov.arith_restrict_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_restrict_curve

/-- info: 'Bogomolov.sampleMixed_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sampleMixed_restrict

/-- info: 'Bogomolov.arith_cramer_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_cramer_map

/-- info: 'Bogomolov.arith_arch_minor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_arch_minor

/-- info: 'Bogomolov.SeriesChart.arch_replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.arch_replacement

/-- info: 'Bogomolov.SeriesChart.arch_minor_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.arch_minor_estimate

/-- info: 'Bogomolov.rankPrefix_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rankPrefix_finite

/-- info: 'Bogomolov.rankPrefix_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rankPrefix_dimension

/-- info: 'Bogomolov.rankPrefix_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rankPrefix_product

/-- info: 'Bogomolov.PowerSmall.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PowerSmall.product

/-- info: 'Bogomolov.arithImageMap_onto' does not depend on any axioms -/
#guard_msgs in
#print axioms Bogomolov.arithImageMap_onto

/-- info: 'Bogomolov.arith_locus_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_locus_image

/-- info: 'Bogomolov.KummerPresentation.doubledImage_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.doubledImage_integral

/-- info: 'Bogomolov.KummerPresentation.doubledImage_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.doubledImage_degree

/-- info: 'Bogomolov.doubledImage_projectiveMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.doubledImage_projectiveMean

/-- info: 'Bogomolov.KummerPresentation.doubledImage_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.doubledImage_mean

/-- info: 'Bogomolov.KummerPresentation.doubledImage_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.doubledImage_intersection

/-- info: 'Bogomolov.hilbertMean_outer_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hilbertMean_outer_sharp

/-- info: 'Bogomolov.outer_hilbert_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.outer_hilbert_limit

/-- info: 'Bogomolov.projectiveMean_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMean_outer

/-- info: 'Bogomolov.KummerPresentation.arithmeticMean_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.arithmeticMean_outer

/-- info: 'Bogomolov.KummerPresentation.upperHilbert_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.upperHilbert_outer

/-- info: 'Bogomolov.KummerPresentation.outer_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.outer_intersection

/-- info: 'Bogomolov.geo_hyper_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_hyper_scalar

/-- info: 'Bogomolov.geo_geometric_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_geometric_scalar

/-- info: 'Bogomolov.geo_hyper_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_hyper_geometric

/-- info: 'Bogomolov.geo_generic_map_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_map_irreducible

/-- info: 'Bogomolov.geo_hyperplane_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_hyperplane_fraction

/-- info: 'Bogomolov.geo_hyperplane_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_hyperplane_generic

/-- info: 'Bogomolov.geo_projective_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projective_nonzero

/-- info: 'Bogomolov.geo_projective_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projective_open

/-- info: 'Bogomolov.geoClass_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoClass_injective

/-- info: 'Bogomolov.geo_basic_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_basic_open

/-- info: 'Bogomolov.geo_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_open

/-- info: 'Bogomolov.geo_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_closed

/-- info: 'Bogomolov.geo_join_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_join_fields

/-- info: 'Bogomolov.geo_join_germs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_join_germs

/-- info: 'Bogomolov.geo_analytic_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_analytic_eval

/-- info: 'Bogomolov.geo_analytic_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_analytic_poly

/-- info: 'Bogomolov.geo_curve_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_curve_eval

/-- info: 'Bogomolov.geo_curve_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_curve_poly

/-- info: 'Bogomolov.geo_curve_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_curve_line

/-- info: 'Bogomolov.geo_poly_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_poly_fderiv

/-- info: 'Bogomolov.GeoNormal.strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.strict

/-- info: 'Bogomolov.GeoNormal.inverse_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.inverse_left

/-- info: 'Bogomolov.GeoNormal.inverse_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.inverse_right

/-- info: 'Bogomolov.GeoNormal.inverse_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.inverse_center

/-- info: 'Bogomolov.GeoNormal.inverse_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.inverse_strict

/-- info: 'Bogomolov.GeoNormal.inverse_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.inverse_analytic

/-- info: 'Bogomolov.verticalMoment_symmetrize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.verticalMoment_symmetrize

/-- info: 'Bogomolov.verticalMoment_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.verticalMoment_nonpos

/-- info: 'Bogomolov.verticalMoment_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.verticalMoment_expansion

/-- info: 'Bogomolov.squareMetric_vertical_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareMetric_vertical_index

/-- info: 'Bogomolov.metric_span_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_span_split

/-- info: 'Bogomolov.squareMetric_vertical_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareMetric_vertical_kernel

/-- info: 'Bogomolov.biFlatten_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biFlatten_apply

/-- info: 'Bogomolov.biEvaluation_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biEvaluation_ray

/-- info: 'Bogomolov.biHeight_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biHeight_ray

/-- info: 'Bogomolov.scaledDiagonal_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scaledDiagonal_integral

/-- info: 'Bogomolov.biHeight_ray_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biHeight_ray_limit

/-- info: 'Bogomolov.biSeries_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSeries_pull

/-- info: 'Bogomolov.biRank_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_restriction

/-- info: 'Bogomolov.projectiveMixed_restriction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMixed_restriction_le

/-- info: 'Bogomolov.arith_infinite_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_infinite_extension

/-- info: 'Bogomolov.arith_charts_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_charts_with

/-- info: 'Bogomolov.arith_charts_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_charts_pair

/-- info: 'Bogomolov.arith_sum_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_sum_blocks

/-- info: 'Bogomolov.arithExtend_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithExtend_mean

/-- info: 'Bogomolov.arith_fin_staircase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_fin_staircase

/-- info: 'Bogomolov.seriesMaximum_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMaximum_past

/-- info: 'Bogomolov.seriesMaximum_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMaximum_antitone

/-- info: 'Bogomolov.seriesMaximum_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMaximum_sum_le

/-- info: 'Bogomolov.seriesMaximum_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.seriesMaximum_sparse

/-- info: 'Bogomolov.geoGermPoly_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGermPoly_coeff

/-- info: 'Bogomolov.geoGermPoly_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGermPoly_injective

/-- info: 'Bogomolov.geoGermPoly_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGermPoly_monomial

/-- info: 'Bogomolov.geoGermPoly_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGermPoly_lift

/-- info: 'Bogomolov.geo_germ_units' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_units

/-- info: 'Bogomolov.geoPlane_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPlane_ae

/-- info: 'Bogomolov.TorusSample.geo_mean_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.geo_mean_positive

/-- info: 'Bogomolov.TorusSample.geo_mean_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.geo_mean_kernel

/-- info: 'Bogomolov.GeoExtension.coords_metricCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.coords_metricCone

/-- info: 'Bogomolov.GeoExtension.entire_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.entire_cone

/-- info: 'Bogomolov.QuarticLift.germ_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.germ_step

/-- info: 'Bogomolov.GeoExtension.quartic_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.quartic_represents

/-- info: 'Bogomolov.GeoExtension.model_doubling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.model_doubling

/-- info: 'Bogomolov.GeoExtension.model_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.model_range

/-- info: 'Bogomolov.geo_postcompose_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_postcompose_ne

/-- info: 'Bogomolov.geo_left_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_left_factor

/-- info: 'Bogomolov.geo_transport_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_transport_eval

/-- info: 'Bogomolov.GeoTransport.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoTransport.const

/-- info: 'Bogomolov.geo_transport_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_transport_exists

/-- info: 'Bogomolov.GeoTransport.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoTransport.add

/-- info: 'Bogomolov.GeoTransport.nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoTransport.nsmul

/-- info: 'Bogomolov.GeoNormal.line_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.line_derivative

/-- info: 'Bogomolov.GeoNormal.line_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.line_zero

/-- info: 'Bogomolov.GeoNormal.inverse_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoNormal.inverse_cone

/-- info: 'Bogomolov.geo_strict_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_strict_eval

/-- info: 'Bogomolov.geoSecant_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSecant_norm

/-- info: 'Bogomolov.geoSecant_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSecant_zero

/-- info: 'Bogomolov.geo_secant_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_secant_projection

/-- info: 'Bogomolov.biMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biMap_zero

/-- info: 'Bogomolov.biMap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biMap_mem

/-- info: 'Bogomolov.biMap_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biMap_lift

/-- info: 'Bogomolov.biMap_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biMap_pull

/-- info: 'Bogomolov.bi_saturation_of_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bi_saturation_of_division

/-- info: 'Bogomolov.bi_cut_colon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bi_cut_colon

/-- info: 'Bogomolov.bi_cut_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.bi_cut_rank

/-- info: 'Bogomolov.SeriesSaturated.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesSaturated.pull

/-- info: 'Bogomolov.RegularSeries.successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.successor

/-- info: 'Bogomolov.complementSpace_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.complementSpace_finite

/-- info: 'Bogomolov.RegularSeries.complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.complement

/-- info: 'Bogomolov.series_of_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_of_homogeneous

/-- info: 'Bogomolov.series_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_saturation

/-- info: 'Bogomolov.RegularSeries.saturated_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.saturated_complement

/-- info: 'Bogomolov.SeriesChart.arch_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.arch_slope

/-- info: 'Bogomolov.SeriesChart.arch_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.arch_small

/-- info: 'Bogomolov.integral_veronese_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integral_veronese_map

/-- info: 'Bogomolov.archBound_powerSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archBound_powerSmall

/-- info: 'Bogomolov.ChartsOver.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ChartsOver.mono

/-- info: 'Bogomolov.arith_chart_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_chart_field

/-- info: 'Bogomolov.arith_finite_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_finite_fields

/-- info: 'Bogomolov.arith_common_chart_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_common_chart_field

/-- info: 'Bogomolov.arith_common_locus_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_common_locus_field

/-- info: 'Bogomolov.arith_curve_series_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_curve_series_limit

/-- info: 'Bogomolov.arith_sparse_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_sparse_average

/-- info: 'Bogomolov.powerSmall_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSmall_average

/-- info: 'Bogomolov.powerSmall_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.powerSmall_curve

/-- info: 'Bogomolov.geoGermPoly_nonunit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGermPoly_nonunit

/-- info: 'Bogomolov.geoGermPoly_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGermPoly_irreducible

/-- info: 'Bogomolov.GeoMap.jet_locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoMap.jet_locus

/-- info: 'Bogomolov.normJet_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.normJet_rescale

/-- info: 'Bogomolov.geoForward_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoForward_jet

/-- info: 'Bogomolov.geoOriginJet_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoOriginJet_mem

/-- info: 'Bogomolov.geoForward_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoForward_vanish

/-- info: 'Bogomolov.geoForward_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoForward_iff

/-- info: 'Bogomolov.geo_generic_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generic_coordinates

/-- info: 'Bogomolov.geo_germ_power' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_power

/-- info: 'Bogomolov.geo_germ_translated_power' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_translated_power

/-- info: 'Bogomolov.geo_germ_specialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_specialize

/-- info: 'Bogomolov.geo_power_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_power_surjective

/-- info: 'Bogomolov.geo_chart_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_chart_exists

/-- info: 'Bogomolov.GeoChart.coord_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.coord_val

/-- info: 'Bogomolov.GeoChart.coord_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.coord_center

/-- info: 'Bogomolov.GeoChart.lift_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.lift_exists

/-- info: 'Bogomolov.GeoChart.lift_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.lift_unique

/-- info: 'Bogomolov.GeoChart.lift_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.lift_mem

/-- info: 'Bogomolov.GeoChart.lift_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.lift_pivot

/-- info: 'Bogomolov.GeoChart.lift_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.lift_velocity

/-- info: 'Bogomolov.GeoChart.coord_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.coord_lift

/-- info: 'Bogomolov.GeoChart.lift_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.lift_coord

/-- info: 'Bogomolov.geoSpecial_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSpecial_eval

/-- info: 'Bogomolov.geoSpecial_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSpecial_ne

/-- info: 'Bogomolov.geo_coordinate_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_coordinate_relation

/-- info: 'Bogomolov.geo_fiber_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_fiber_polynomial

/-- info: 'Bogomolov.geo_fiber_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_fiber_candidates

/-- info: 'Bogomolov.power_hilbert_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.power_hilbert_kernel

/-- info: 'Bogomolov.graded_cut_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.graded_cut_division

/-- info: 'Bogomolov.biSeries_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSeries_clear

/-- info: 'Bogomolov.SeriesSaturated.mixedLead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesSaturated.mixedLead

/-- info: 'Bogomolov.RegularSeries.mixed_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.mixed_saturated

/-- info: 'Bogomolov.projectiveMixed_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMixed_restriction

/-- info: 'Bogomolov.GaugeProduct.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GaugeProduct.small

/-- info: 'Bogomolov.gauge_mean_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gauge_mean_estimate

/-- info: 'Bogomolov.GaugeProduct.mean_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GaugeProduct.mean_bound

/-- info: 'Bogomolov.geoGermPoly_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGermPoly_map

/-- info: 'Bogomolov.geo_bertini_hypersurface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_bertini_hypersurface

/-- info: 'Bogomolov.GeoDualContinuous.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoDualContinuous.mul

/-- info: 'Bogomolov.geoDualContinuous_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDualContinuous_eval

/-- info: 'Bogomolov.GeoDualContinuous.zeroSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoDualContinuous.zeroSet

/-- info: 'Bogomolov.geoForwardEquation_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoForwardEquation_scale

/-- info: 'Bogomolov.geoForwardEquation_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoForwardEquation_rep

/-- info: 'Bogomolov.geoForwardEquation_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoForwardEquation_continuous

/-- info: 'Bogomolov.geoForwardEquation_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoForwardEquation_closed

/-- info: 'Bogomolov.geoPlane_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPlane_graph

/-- info: 'Bogomolov.geo_restrict_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_restrict_irreducible

/-- info: 'Bogomolov.geoZarGroup_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoZarGroup_power

/-- info: 'Bogomolov.GeoChart.normal_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.normal_center

/-- info: 'Bogomolov.GeoChart.param_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.param_zero

/-- info: 'Bogomolov.GeoChart.param_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.param_analytic

/-- info: 'Bogomolov.GeoChart.param_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.param_strict

/-- info: 'Bogomolov.GeoChart.param_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.param_velocity

/-- info: 'Bogomolov.GeoChart.param_equations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.param_equations

/-- info: 'Bogomolov.GeoChart.param_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.param_project

/-- info: 'Bogomolov.GeoChart.param_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.param_pivot

/-- info: 'Bogomolov.GeoChart.coord_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.coord_param

/-- info: 'Bogomolov.GeoChart.param_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.param_coord

/-- info: 'Bogomolov.geo_line_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_line_roots

/-- info: 'Bogomolov.geo_polynomial_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_polynomial_ae

/-- info: 'Bogomolov.geo_fiber_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_fiber_bound

/-- info: 'Bogomolov.slice_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.slice_dimension

/-- info: 'Bogomolov.slice_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.slice_degree

/-- info: 'Bogomolov.arith_cut_first_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_cut_first_le

/-- info: 'Bogomolov.ProjectiveFlag.start_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.start_integral

/-- info: 'Bogomolov.ProjectiveFlag.first_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.first_le

/-- info: 'Bogomolov.firstDegree_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.firstDegree_complement

/-- info: 'Bogomolov.ProjectiveFlag.first_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.first_degree

/-- info: 'Bogomolov.gaugeFloor_of_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gaugeFloor_of_change

/-- info: 'Bogomolov.GaugeFloor.mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GaugeFloor.mean

/-- info: 'Bogomolov.gauge_error_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gauge_error_limit

/-- info: 'Bogomolov.GaugeFloor.curve_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GaugeFloor.curve_bound

/-- info: 'Bogomolov.GaugeFloor.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GaugeFloor.index

/-- info: 'Bogomolov.GeoGeneral.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoGeneral.mono

/-- info: 'Bogomolov.GeoGeneral.and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoGeneral.and

/-- info: 'Bogomolov.geo_general_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_finite

/-- info: 'Bogomolov.GeoGeneral.exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoGeneral.exists

/-- info: 'Bogomolov.geo_general_basic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_basic

/-- info: 'Bogomolov.geo_general_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_all

/-- info: 'Bogomolov.geo_general_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_avoid

/-- info: 'Bogomolov.geo_projection_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_distance

/-- info: 'Bogomolov.geo_projection_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_inner

/-- info: 'Bogomolov.geo_projection_measurable_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_measurable_sq

/-- info: 'Bogomolov.geo_projection_measurable_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_measurable_inner

/-- info: 'Bogomolov.geo_projection_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_measurable

/-- info: 'Bogomolov.geo_projection_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_integrable

/-- info: 'Bogomolov.geo_vertical_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_vertical_finite

/-- info: 'Bogomolov.geo_graph_closed_of_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_graph_closed_of_dimension

/-- info: 'Bogomolov.geoScale_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoScale_smul

/-- info: 'Bogomolov.geoScale_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoScale_pivot

/-- info: 'Bogomolov.geoScale_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoScale_self

/-- info: 'Bogomolov.geoScale_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoScale_rep

/-- info: 'Bogomolov.geoScale_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoScale_continuousAt

/-- info: 'Bogomolov.geoScale_rep_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoScale_rep_continuousAt

/-- info: 'Bogomolov.geoRep_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRep_self

/-- info: 'Bogomolov.geoRep_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRep_continuousAt

/-- info: 'Bogomolov.geoRep_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRep_eventually

/-- info: 'Bogomolov.geo_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tendsto

/-- info: 'Bogomolov.geo_integral_specialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_integral_specialize

/-- info: 'Bogomolov.geo_integral_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_integral_root

/-- info: 'Bogomolov.graphRestriction_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.graphRestriction_curve

/-- info: 'Bogomolov.graphRestriction_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.graphRestriction_degree

/-- info: 'Bogomolov.graphRestriction_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.graphRestriction_joint

/-- info: 'Bogomolov.ProjectiveFlag.curve_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.curve_index

/-- info: 'Bogomolov.arith_bi_lead_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_bi_lead_cut

/-- info: 'Bogomolov.arith_cut_birank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_cut_birank

/-- info: 'Bogomolov.arith_cut_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_cut_mixed

/-- info: 'Bogomolov.ProjectiveFlag.mixed_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.mixed_degree

/-- info: 'Bogomolov.SparseFlag.flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.flag

/-- info: 'Bogomolov.SparseFlag.volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.volume

/-- info: 'Bogomolov.SparseFlag.curve_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.curve_mean

/-- info: 'Bogomolov.geo_field_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_field_generators

/-- info: 'Bogomolov.geo_finite_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_finite_extension

/-- info: 'Bogomolov.geo_general_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_primitive

/-- info: 'Bogomolov.geo_fraction_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_fraction_generators

/-- info: 'Bogomolov.geo_general_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_affine

/-- info: 'Bogomolov.geo_general_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_regular

/-- info: 'Bogomolov.geo_general_regular_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_regular_mod

/-- info: 'Bogomolov.geo_general_regular_combination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_regular_combination

/-- info: 'Bogomolov.geo_list_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_list_select

/-- info: 'Bogomolov.geoResidual_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoResidual_mem

/-- info: 'Bogomolov.geoResidual_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoResidual_inner

/-- info: 'Bogomolov.geoResidual_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoResidual_nonzero

/-- info: 'Bogomolov.geo_prepend_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_prepend_orthonormal

/-- info: 'Bogomolov.geoPull_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPull_rep

/-- info: 'Bogomolov.geoPull_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPull_eq

/-- info: 'Bogomolov.geoPull_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPull_mem

/-- info: 'Bogomolov.geo_tendsto_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tendsto_scaled

/-- info: 'Bogomolov.GeoChart.vector_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.vector_center

/-- info: 'Bogomolov.GeoChart.vector_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.vector_continuous

/-- info: 'Bogomolov.GeoChart.point_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.point_nonzero

/-- info: 'Bogomolov.GeoChart.point_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.point_mem

/-- info: 'Bogomolov.GeoChart.point_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.point_rep

/-- info: 'Bogomolov.GeoChart.point_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.point_normalized

/-- info: 'Bogomolov.GeoChart.vector_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.vector_point

/-- info: 'Bogomolov.GeoChart.point_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.point_continuous

/-- info: 'Bogomolov.GeoChart.point_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.point_center

/-- info: 'Bogomolov.GeoChart.point_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.point_vector

/-- info: 'Bogomolov.geo_polynomial_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_polynomial_dense

/-- info: 'Bogomolov.geo_near_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_near_root

/-- info: 'Bogomolov.geoPairEval_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairEval_continuous

/-- info: 'Bogomolov.geoCauchyBound_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCauchyBound_continuous

/-- info: 'Bogomolov.geo_root_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_root_approx

/-- info: 'Bogomolov.geo_bounded_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_bounded_roots

/-- info: 'Bogomolov.RegularSeries.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.trans

/-- info: 'Bogomolov.square_series_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.square_series_fst

/-- info: 'Bogomolov.square_series_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.square_series_snd

/-- info: 'Bogomolov.KummerPresentation.regular_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.regular_sum

/-- info: 'Bogomolov.KummerPresentation.regular_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.regular_difference

/-- info: 'Bogomolov.RegularSeries.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.square

/-- info: 'Bogomolov.KummerPresentation.sum_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.sum_pull

/-- info: 'Bogomolov.KummerPresentation.difference_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.difference_pull

/-- info: 'Bogomolov.KummerPresentation.off_flag_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.off_flag_index

/-- info: 'Bogomolov.biSlice_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSlice_apply

/-- info: 'Bogomolov.biSlice_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSlice_image

/-- info: 'Bogomolov.biSlice_grass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biSlice_grass

/-- info: 'Bogomolov.arith_cut_bigrass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_cut_bigrass

/-- info: 'Bogomolov.geoTuple_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTuple_range

/-- info: 'Bogomolov.geo_general_birational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_birational

/-- info: 'Bogomolov.GeoBirational.denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoBirational.denominator

/-- info: 'Bogomolov.GeoBirational.common_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoBirational.common_denominator

/-- info: 'Bogomolov.GeoRegularMod.swap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Bogomolov.GeoRegularMod.swap

/-- info: 'Bogomolov.GeoRegularMod.pow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Bogomolov.GeoRegularMod.pow

/-- info: 'Bogomolov.geo_subalgebra_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_subalgebra_pull

/-- info: 'Bogomolov.geo_prime_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_prime_transfer

/-- info: 'Bogomolov.geoPairFrame_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairFrame_rotate

/-- info: 'Bogomolov.geoPairFrame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairFrame_iff

/-- info: 'Bogomolov.geoJ_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoJ_skew

/-- info: 'Bogomolov.geo_pair_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_pair_prepend

/-- info: 'Bogomolov.geoPairResidual_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairResidual_inner

/-- info: 'Bogomolov.geoPairResidual_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairResidual_nonzero

/-- info: 'Bogomolov.geo_local_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_local_homeomorph

/-- info: 'Bogomolov.geoRep_continuous_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRep_continuous_near

/-- info: 'Bogomolov.GeoChart.vector_continuous_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.vector_continuous_near

/-- info: 'Bogomolov.GeoChart.pointIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.pointIn_eq

/-- info: 'Bogomolov.GeoChart.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.homeomorph

/-- info: 'Bogomolov.GeoChart.ambient_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.ambient_homeomorph

/-- info: 'Bogomolov.geoParameter_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoParameter_eval

/-- info: 'Bogomolov.geoParameter_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoParameter_root

/-- info: 'Bogomolov.geo_approximate_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_approximate_one

/-- info: 'Bogomolov.arith_correct_grass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_correct_grass

/-- info: 'Bogomolov.SparseFlag.cost_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.cost_nonneg

/-- info: 'Bogomolov.biRank_real_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_real_nonneg

/-- info: 'Bogomolov.biPieceHeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biPieceHeight_nonneg

/-- info: 'Bogomolov.correctedHeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.correctedHeight_nonneg

/-- info: 'Bogomolov.correctedHeight_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.correctedHeight_step

/-- info: 'Bogomolov.SparseFlag.biheight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.biheight

/-- info: 'Bogomolov.geo_irreducible_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_irreducible_relation

/-- info: 'Bogomolov.geo_hypersurface_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_hypersurface_equation

/-- info: 'Bogomolov.geoPairValue_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairValue_reverse

/-- info: 'Bogomolov.geoPairTerm_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairTerm_swap

/-- info: 'Bogomolov.geoPairTerm_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairTerm_aligned

/-- info: 'Bogomolov.geoPairTerm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairTerm_nonneg

/-- info: 'Bogomolov.geoOrientationFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoOrientationFactor_pos

/-- info: 'Bogomolov.planeEntry_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.planeEntry_norm

/-- info: 'Bogomolov.planeGram_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.planeGram_det

/-- info: 'Bogomolov.planeGram_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.planeGram_nonneg

/-- info: 'Bogomolov.planeGram_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.planeGram_sqrt

/-- info: 'Bogomolov.geo_holomorphic_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_holomorphic_const

/-- info: 'Bogomolov.GeoHolomorphic.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoHolomorphic.congr

/-- info: 'Bogomolov.GeoHolomorphic.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoHolomorphic.comp

/-- info: 'Bogomolov.geo_analytic_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_analytic_coord

/-- info: 'Bogomolov.geoScale_analyticAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoScale_analyticAt

/-- info: 'Bogomolov.GeoHolomorphic.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoHolomorphic.normalized

/-- info: 'Bogomolov.GeoHolomorphic.continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoHolomorphic.continuousAt

/-- info: 'Bogomolov.GeoHolomorphic.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoHolomorphic.split

/-- info: 'Bogomolov.GeoHolomorphic.sum_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoHolomorphic.sum_diff

/-- info: 'Bogomolov.GeoHolomorphic.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoHolomorphic.add

/-- info: 'Bogomolov.GeoHolomorphic.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoHolomorphic.sub

/-- info: 'Bogomolov.GeoChart.point_holomorphic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.point_holomorphic

/-- info: 'Bogomolov.GeoChart.vector_holomorphic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.vector_holomorphic

/-- info: 'Bogomolov.geo_separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_separator

/-- info: 'Bogomolov.geo_character_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_character_approximation

/-- info: 'Bogomolov.arith_affine_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_affine_ratio

/-- info: 'Bogomolov.arith_flag_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_flag_limit

/-- info: 'Bogomolov.RegularSeries.locus_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.locus_integral

/-- info: 'Bogomolov.biPieceHeight_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biPieceHeight_limit

/-- info: 'Bogomolov.biRank_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biRank_limit

/-- info: 'Bogomolov.correctedHeight_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.correctedHeight_limit

/-- info: 'Bogomolov.geoSectionSubst_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSectionSubst_linear

/-- info: 'Bogomolov.geoLinearEquation_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLinearEquation_nonzero

/-- info: 'Bogomolov.geoSectionSubst_factoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSectionSubst_factoring

/-- info: 'Bogomolov.geo_section_dvd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_section_dvd_iff

/-- info: 'Bogomolov.geo_section_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_section_prime

/-- info: 'Bogomolov.GeoHolomorphic.form_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoHolomorphic.form_local

/-- info: 'Bogomolov.geo_holomorphic_zariski' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_holomorphic_zariski

/-- info: 'Bogomolov.geo_holomorphic_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_holomorphic_identity

/-- info: 'Bogomolov.geo_holomorphic_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_holomorphic_irreducible

/-- info: 'Bogomolov.GeoPatch.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoPatch.apply

/-- info: 'Bogomolov.GeoPatch.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoPatch.transition

/-- info: 'Bogomolov.GeoPatch.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoPatch.linear

/-- info: 'Bogomolov.geoPatch_of_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPatch_of_lift

/-- info: 'Bogomolov.geo_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_atlas

/-- info: 'Bogomolov.GeoHolomorphic.bounded_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoHolomorphic.bounded_rep

/-- info: 'Bogomolov.geo_veronese_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_veronese_analytic

/-- info: 'Bogomolov.geo_veronese_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_veronese_norm

/-- info: 'Bogomolov.geo_veronese_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_veronese_smul

/-- info: 'Bogomolov.geoProjectiveSize_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProjectiveSize_bound

/-- info: 'Bogomolov.geoProjectiveSize_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProjectiveSize_rescale

/-- info: 'Bogomolov.scaledDiagonal_locus_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scaledDiagonal_locus_dimension

/-- info: 'Bogomolov.SparseFlag.bivolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.bivolume

/-- info: 'Bogomolov.SparseFlag.bivolume_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.bivolume_positive

/-- info: 'Bogomolov.geoLinearEquation_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLinearEquation_eval

/-- info: 'Bogomolov.geoLinearEquation_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLinearEquation_regular

/-- info: 'Bogomolov.geo_prime_directions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_prime_directions

/-- info: 'Bogomolov.geo_ambient_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_ambient_atlas

/-- info: 'Bogomolov.geo_subvariety_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_subvariety_atlas

/-- info: 'Bogomolov.geo_regular_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_regular_atlas

/-- info: 'Bogomolov.geo_siegel_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_siegel_factor

/-- info: 'Bogomolov.geo_siegel_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_siegel_local

/-- info: 'Bogomolov.RegularSeries.slice_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.slice_continuous

/-- info: 'Bogomolov.RegularSeries.scaled_univ_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.scaled_univ_degree

/-- info: 'Bogomolov.RegularSeries.scaled_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.scaled_degree

/-- info: 'Bogomolov.projectiveMean_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projectiveMean_dense

/-- info: 'Bogomolov.RegularSeries.locusVolume_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RegularSeries.locusVolume_dense

/-- info: 'Bogomolov.scaledDiagonal_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.scaledDiagonal_height

/-- info: 'Bogomolov.geoAdjust_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAdjust_selected

/-- info: 'Bogomolov.geoAdjust_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAdjust_outside

/-- info: 'Bogomolov.geoAdjust_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAdjust_general

/-- info: 'Bogomolov.geoAdjust_combination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAdjust_combination

/-- info: 'Bogomolov.geoAdjust_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAdjust_exists

/-- info: 'Bogomolov.geo_continuous_from_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_continuous_from_chart

/-- info: 'Bogomolov.geo_lie_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_lie_group

/-- info: 'Bogomolov.geo_topological_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_topological_group

/-- info: 'Bogomolov.geo_siegel_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_siegel_rank

/-- info: 'Bogomolov.biHeight_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biHeight_left

/-- info: 'Bogomolov.biPieceHeight_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.biPieceHeight_left

/-- info: 'Bogomolov.pieceHeight_ray_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pieceHeight_ray_limit

/-- info: 'Bogomolov.SparseFlag.axis_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.axis_bound

/-- info: 'Bogomolov.ProjectiveExpansion.slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.slice

/-- info: 'Bogomolov.series_degree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_degree_le

/-- info: 'Bogomolov.ProjectiveExpansion.error_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.error_limit

/-- info: 'Bogomolov.ProjectiveExpansion.volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.volume

/-- info: 'Bogomolov.ProjectiveExpansion.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.regular

/-- info: 'Bogomolov.ProjectiveExpansion.locus_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveExpansion.locus_volume

/-- info: 'Bogomolov.linear_height_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.linear_height_witness

/-- info: 'Bogomolov.BiWitness.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BiWitness.height

/-- info: 'Bogomolov.geo_generator_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_generator_basis

/-- info: 'Bogomolov.geo_basis_with_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_basis_with_constant

/-- info: 'Bogomolov.geo_affine_bertini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_affine_bertini

/-- info: 'Bogomolov.geoLink_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLink_compact

/-- info: 'Bogomolov.geoLink_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLink_ne

/-- info: 'Bogomolov.geo_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_compact

/-- info: 'Bogomolov.geo_second_countable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_second_countable

/-- info: 'Bogomolov.geo_hausdorff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_hausdorff

/-- info: 'Bogomolov.geo_polynomial_dies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_polynomial_dies

/-- info: 'Bogomolov.geo_siegel_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_siegel_dimension

/-- info: 'Bogomolov.SparseFlag.axis_dense_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.axis_dense_bound

/-- info: 'Bogomolov.SparseFlag.trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.trace_bound

/-- info: 'Bogomolov.sectionSet_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_diagonal

/-- info: 'Bogomolov.sectionSet_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_power

/-- info: 'Bogomolov.sectionSet_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_scaled

/-- info: 'Bogomolov.sectionSet_select' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_select

/-- info: 'Bogomolov.sectionSet_slice' depends on axioms: [Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_slice

/-- info: 'Bogomolov.sectionSet_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_linear

/-- info: 'Bogomolov.sectionSet_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_regular

/-- info: 'Bogomolov.sectionSet_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_topology

/-- info: 'Bogomolov.sectionSet_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_hilbert

/-- info: 'Bogomolov.sectionSet_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_dimension

/-- info: 'Bogomolov.sectionSet_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_degree

/-- info: 'Bogomolov.sectionSet_absHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_absHeight

/-- info: 'Bogomolov.sectionSet_grass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_grass_le

/-- info: 'Bogomolov.sectionSet_pieceHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_pieceHeight

/-- info: 'Bogomolov.sectionSet_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_nonzero

/-- info: 'Bogomolov.sectionSet_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_volume

/-- info: 'Bogomolov.sectionSet_regular_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_regular_right

/-- info: 'Bogomolov.sectionSet_regular_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_regular_left

/-- info: 'Bogomolov.sectionSet_firstDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_firstDegree

/-- info: 'Bogomolov.map_biSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.map_biSeries

/-- info: 'Bogomolov.BiFaithful.nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BiFaithful.nonzero

/-- info: 'Bogomolov.BiFaithful.left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BiFaithful.left

/-- info: 'Bogomolov.BiFaithful.right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BiFaithful.right

/-- info: 'Bogomolov.BiFaithful.cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BiFaithful.cross

/-- info: 'Bogomolov.projective_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.projective_multiplier

/-- info: 'Bogomolov.geo_independent_of_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_independent_of_generated

/-- info: 'Bogomolov.geo_ratios_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_ratios_independent

/-- info: 'Bogomolov.geoRatioCoord_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRatioCoord_self

/-- info: 'Bogomolov.geoRatioCoord_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRatioCoord_adjoin

/-- info: 'Bogomolov.geoRatioCoord_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRatioCoord_independent

/-- info: 'Bogomolov.geo_chart_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_chart_partition

/-- info: 'Bogomolov.affinePart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.affinePart_eq

/-- info: 'Bogomolov.atlas_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.atlas_of_local

/-- info: 'Bogomolov.geo_open_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_open_subgroup

/-- info: 'Bogomolov.geo_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_connected

/-- info: 'Bogomolov.geo_surjective_of_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_surjective_of_nhds

/-- info: 'Bogomolov.archFiberEmbedding_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archFiberEmbedding_over

/-- info: 'Bogomolov.ProjectiveMetricModel.archHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.archHomeomorph_apply

/-- info: 'Bogomolov.ProjectiveMetricModel.arch_doubling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.arch_doubling

/-- info: 'Bogomolov.ProjectiveMetricModel.arch_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.arch_compact

/-- info: 'Bogomolov.ProjectiveMetricModel.archPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.archPoint_mem

/-- info: 'Bogomolov.ArchMetricWeight.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.bounded

/-- info: 'Bogomolov.ArchMetricWeight.square_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.square_uniform

/-- info: 'Bogomolov.ArchMetricWeight.uniform_point_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.uniform_point_change

/-- info: 'Bogomolov.arith_trace_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_trace_power

/-- info: 'Bogomolov.arith_trace_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_trace_choose

/-- info: 'Bogomolov.arith_trace_optimization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_trace_optimization

/-- info: 'Bogomolov.SparseFlag.trace_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.trace_curve

/-- info: 'Bogomolov.SectionFamily.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.ext

/-- info: 'Bogomolov.SectionFamily.sections_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.sections_add

/-- info: 'Bogomolov.SectionFamily.sections_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.sections_zero

/-- info: 'Bogomolov.SectionFamily.sections_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.sections_smul

/-- info: 'Bogomolov.SectionFamily.nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.nonzero

/-- info: 'Bogomolov.SectionFamily.sectionSet_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.sectionSet_coords

/-- info: 'Bogomolov.sectionFamily_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_sections

/-- info: 'Bogomolov.sectionFamily_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_coords

/-- info: 'Bogomolov.SectionFamily.add_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.add_coords

/-- info: 'Bogomolov.SectionFamily.smul_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.smul_coords

/-- info: 'Bogomolov.SectionFamily.scaled_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.scaled_coords

/-- info: 'Bogomolov.sectionFamily_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_diagonal

/-- info: 'Bogomolov.sectionFamily_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_power

/-- info: 'Bogomolov.unbounded_nat_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.unbounded_nat_factor

/-- info: 'Bogomolov.asymptotic_dominance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.asymptotic_dominance

/-- info: 'Bogomolov.KummerPresentation.canonical_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.canonical_bounded

/-- info: 'Bogomolov.BiWitness.canonical_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BiWitness.canonical_compare

/-- info: 'Bogomolov.canonical_le_of_mixed_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonical_le_of_mixed_degree

/-- info: 'Bogomolov.geo_normalized_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_normalized_eval

/-- info: 'Bogomolov.geo_normalized_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_normalized_clear

/-- info: 'Bogomolov.geo_normalized_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_normalized_dvd

/-- info: 'Bogomolov.regular_affine_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.regular_affine_atlas

/-- info: 'Bogomolov.pivot_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pivot_equiv

/-- info: 'Bogomolov.exists_regular_affine_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.exists_regular_affine_atlas

/-- info: 'Bogomolov.geo_holomorphic_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_holomorphic_two

/-- info: 'Bogomolov.GeoAddChart.plus_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.plus_analytic

/-- info: 'Bogomolov.GeoAddChart.minus_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.minus_analytic

/-- info: 'Bogomolov.GeoAddChart.field_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.field_smooth

/-- info: 'Bogomolov.GeoAddChart.zero_direction_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.zero_direction_right

/-- info: 'Bogomolov.GeoAddChart.sum_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.sum_derivative

/-- info: 'Bogomolov.ArchMetricWeight.heightOver_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.heightOver_extension

/-- info: 'Bogomolov.ArchMetricWeight.heightOver_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.heightOver_scale

/-- info: 'Bogomolov.ProjectiveMetricModel.aligned_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.aligned_mem

/-- info: 'Bogomolov.ArchMetricWeight.heightOver_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.heightOver_self

/-- info: 'Bogomolov.ArchMetricWeight.heightOver_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.heightOver_bound

/-- info: 'Bogomolov.ProjectiveMetricModel.algebraic_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.algebraic_point

/-- info: 'Bogomolov.ArchMetricWeight.heightOver_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.heightOver_congr

/-- info: 'Bogomolov.ArchMetricWeight.algebraicHeight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.algebraicHeight_eq

/-- info: 'Bogomolov.ArchMetricWeight.algebraicHeight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchMetricWeight.algebraicHeight_bound

/-- info: 'Bogomolov.ProjectiveMetricModel.enlarge_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.enlarge_lift

/-- info: 'Bogomolov.KummerPresentation.model_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.model_over

/-- info: 'Bogomolov.sectionFamily_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_regular

/-- info: 'Bogomolov.sectionFamily_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_self

/-- info: 'Bogomolov.sectionFamily_recovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_recovers

/-- info: 'Bogomolov.SectionFamily.RegularOn.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.RegularOn.add

/-- info: 'Bogomolov.SectionFamily.RegularOn.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.RegularOn.smul

/-- info: 'Bogomolov.SectionFamily.Recovers.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.Recovers.add

/-- info: 'Bogomolov.SectionFamily.Recovers.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.Recovers.smul

/-- info: 'Bogomolov.SectionFamily.Recovers.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.Recovers.regular

/-- info: 'Bogomolov.SectionFamily.RegularOn.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.RegularOn.trans

/-- info: 'Bogomolov.SectionFamily.RegularOn.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.RegularOn.integral

/-- info: 'Bogomolov.SectionFamily.RegularOn.dimension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.RegularOn.dimension_le

/-- info: 'Bogomolov.SectionFamily.Recovers.dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.Recovers.dimension

/-- info: 'Bogomolov.SectionFamily.RegularOn.zariski_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.RegularOn.zariski_eq

/-- info: 'Bogomolov.geo_chart_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_chart_avoid

/-- info: 'Bogomolov.geo_cut_zero_of_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cut_zero_of_cancel

/-- info: 'Bogomolov.geo_prime_chart_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_prime_chart_cut

/-- info: 'Bogomolov.GeoAddChart.patch_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.patch_sum

/-- info: 'Bogomolov.GeoAddChart.patch_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.patch_sub

/-- info: 'Bogomolov.GeoAddChart.shift_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.shift_motion

/-- info: 'Bogomolov.GeoAddChart.difference_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.difference_velocity

/-- info: 'Bogomolov.GeoAddChart.field_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.field_curve

/-- info: 'Bogomolov.SectionFamily.degree_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.degree_pos

/-- info: 'Bogomolov.sectionFamily_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_degree

/-- info: 'Bogomolov.SectionFamily.trace_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.trace_nonneg

/-- info: 'Bogomolov.sectionFamily_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_trace

/-- info: 'Bogomolov.SectionFamily.trace_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.trace_self

/-- info: 'Bogomolov.SectionFamily.trace_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.trace_add

/-- info: 'Bogomolov.SectionFamily.trace_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.trace_smul

/-- info: 'Bogomolov.SectionFamily.trace_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.trace_curve

/-- info: 'Bogomolov.SectionFamily.degree_on_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.degree_on_flag

/-- info: 'Bogomolov.geo_general_patch_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_patch_cancel

/-- info: 'Bogomolov.geo_general_patch_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_general_patch_all

/-- info: 'Bogomolov.geo_quotient_dvd_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_quotient_dvd_mem

/-- info: 'Bogomolov.GeoAddChart.curve_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.curve_difference

/-- info: 'Bogomolov.GeoAddChart.local_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.local_curve

/-- info: 'Bogomolov.SectionFamily.height_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.height_nonneg

/-- info: 'Bogomolov.sectionFamily_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_height

/-- info: 'Bogomolov.SectionFamily.height_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.height_add

/-- info: 'Bogomolov.SectionFamily.height_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.height_smul

/-- info: 'Bogomolov.sectionFamily_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_volume

/-- info: 'Bogomolov.locusVolume_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.locusVolume_nonneg

/-- info: 'Bogomolov.locusVolume_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.locusVolume_scale

/-- info: 'Bogomolov.SectionFamily.volume_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.volume_smul

/-- info: 'Bogomolov.SectionFamily.volume_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.volume_nonneg

/-- info: 'Bogomolov.arith_pieceHeight_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_pieceHeight_left

/-- info: 'Bogomolov.SectionFamily.pieceHeight_le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.pieceHeight_le_add

/-- info: 'Bogomolov.SectionFamily.volume_le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.volume_le_add

/-- info: 'Bogomolov.SectionFamily.trace_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.trace_reindex

/-- info: 'Bogomolov.SectionFamily.trace_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.trace_base

/-- info: 'Bogomolov.arith_surface_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_surface_polynomial

/-- info: 'Bogomolov.SectionFamily.degree_surface_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.degree_surface_add

/-- info: 'Bogomolov.SectionFamily.trace_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.trace_comm

/-- info: 'Bogomolov.SectionFamily.surface_cut_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.surface_cut_degree

/-- info: 'Bogomolov.geo_polar_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_polar_affine

/-- info: 'Bogomolov.geo_polar_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_polar_powers

/-- info: 'Bogomolov.geo_form_combination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_form_combination

/-- info: 'Bogomolov.geo_form_combination_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_form_combination_eval

/-- info: 'Bogomolov.geo_bertini_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_bertini_polar

/-- info: 'Bogomolov.geoCoord_aeval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCoord_aeval

/-- info: 'Bogomolov.geo_local_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_local_multiple

/-- info: 'Bogomolov.geo_local_division' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_local_division

/-- info: 'Bogomolov.geo_extend_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_extend_local

/-- info: 'Bogomolov.GeoAddChart.one_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.one_parameter

/-- info: 'Bogomolov.boundedProjection_of_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.boundedProjection_of_expansion

/-- info: 'Bogomolov.BoundedProjection.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.select

/-- info: 'Bogomolov.BoundedProjection.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.nonneg

/-- info: 'Bogomolov.BoundedProjection.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.regular

/-- info: 'Bogomolov.BoundedProjection.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.diagonal

/-- info: 'Bogomolov.arith_absHeight_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_absHeight_zero

/-- info: 'Bogomolov.BoundedProjection.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.trans

/-- info: 'Bogomolov.BoundedProjection.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.transfer

/-- info: 'Bogomolov.locusVolume_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.locusVolume_curve

/-- info: 'Bogomolov.SectionFamily.volume_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.volume_curve

/-- info: 'Bogomolov.SectionFamily.index_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.index_bound

/-- info: 'Bogomolov.SectionFamily.index_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.index_nonpos

/-- info: 'Bogomolov.SectionFamily.index_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.index_floor

/-- info: 'Bogomolov.SparseFlag.family_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.family_bound

/-- info: 'Bogomolov.SparseFlag.surface_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.surface_index

/-- info: 'Bogomolov.geo_projective_bertini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projective_bertini

/-- info: 'Bogomolov.GeoAddChart.add_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.add_maps

/-- info: 'Bogomolov.GeoAddChart.rank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.rank_one

/-- info: 'Bogomolov.GeoAddChart.finite_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.finite_sum

/-- info: 'Bogomolov.GeoAddChart.exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.exponential

/-- info: 'Bogomolov.equalProjective.slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.slice

/-- info: 'Bogomolov.equalProjective.locus_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.locus_degree

/-- info: 'Bogomolov.equalProjective.locus_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.locus_dimension

/-- info: 'Bogomolov.BoundedProjection.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.degree

/-- info: 'Bogomolov.equalProjective.locus_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.equalProjective.locus_volume

/-- info: 'Bogomolov.BoundedProjection.volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.volume

/-- info: 'Bogomolov.BoundedProjection.pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.pad

/-- info: 'Bogomolov.BoundedProjection.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.add

/-- info: 'Bogomolov.BoundedProjection.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.smul

/-- info: 'Bogomolov.gauge_curve_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gauge_curve_index

/-- info: 'Bogomolov.sectionFamily_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_mean

/-- info: 'Bogomolov.gauge_family_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gauge_family_index

/-- info: 'Bogomolov.geoUnity_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUnity_infinite

/-- info: 'Bogomolov.geoUnity_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUnity_height

/-- info: 'Bogomolov.geoPolarForms_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPolarForms_homogeneous

/-- info: 'Bogomolov.geoPolarForms_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPolarForms_eval

/-- info: 'Bogomolov.geoPolarForms_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPolarForms_full

/-- info: 'Bogomolov.GeoAddChart.open_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.open_exp

/-- info: 'Bogomolov.GeoAddChart.discrete_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.discrete_exp

/-- info: 'Bogomolov.geo_covering_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_covering_exists

/-- info: 'Bogomolov.SectionFamily.pull_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.pull_coords

/-- info: 'Bogomolov.sectionSet_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_comp

/-- info: 'Bogomolov.SectionFamily.pull_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.pull_sections

/-- info: 'Bogomolov.sectionFamily_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_pull

/-- info: 'Bogomolov.SectionFamily.pull_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.pull_comp

/-- info: 'Bogomolov.SectionFamily.pull_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.pull_add

/-- info: 'Bogomolov.SectionFamily.pull_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.pull_zero

/-- info: 'Bogomolov.SectionFamily.pull_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.pull_smul

/-- info: 'Bogomolov.SectionFamily.split_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.split_add

/-- info: 'Bogomolov.SectionFamily.split_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.split_smul

/-- info: 'Bogomolov.SectionFamily.split_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.split_sections

/-- info: 'Bogomolov.BoundedProjection.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.BoundedProjection.pull

/-- info: 'Bogomolov.SectionFamily.height_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.height_pull

/-- info: 'Bogomolov.SectionFamily.degree_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.degree_add

/-- info: 'Bogomolov.SectionFamily.degree_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.degree_smul

/-- info: 'Bogomolov.SectionFamily.mean_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.mean_nonneg

/-- info: 'Bogomolov.SectionFamily.volume_eq_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.volume_eq_mean

/-- info: 'Bogomolov.SectionFamily.mean_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.mean_add

/-- info: 'Bogomolov.SectionFamily.mean_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.mean_smul

/-- info: 'Bogomolov.geo_sparse_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_sparse_step

/-- info: 'Bogomolov.geo_sparse_flag_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_sparse_flag_degree

/-- info: 'Bogomolov.geo_sparse_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_sparse_flag

/-- info: 'Bogomolov.GeoAddChart.complex_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.complex_derivative

/-- info: 'Bogomolov.GeoAddChart.exp_differentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.exp_differentiable

/-- info: 'Bogomolov.GeoAddChart.exp_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.exp_line

/-- info: 'Bogomolov.GeoAddChart.exp_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.exp_add

/-- info: 'Bogomolov.GeoAddChart.exp_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAddChart.exp_analytic

/-- info: 'Bogomolov.geo_period_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_period_span

/-- info: 'Bogomolov.geo_period_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_period_basis

/-- info: 'Bogomolov.geo_period_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_period_domain

/-- info: 'Bogomolov.geo_period_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_period_volume

/-- info: 'Bogomolov.SectionFamily.Parallelogram.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.Parallelogram.nonneg

/-- info: 'Bogomolov.KummerPresentation.parallelogram_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.parallelogram_bound

/-- info: 'Bogomolov.SectionFamily.Parallelogram.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.Parallelogram.add

/-- info: 'Bogomolov.SectionFamily.Parallelogram.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.Parallelogram.smul

/-- info: 'Bogomolov.SectionFamily.Parallelogram.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.Parallelogram.pull

/-- info: 'Bogomolov.SectionFamily.line_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.line_regular

/-- info: 'Bogomolov.SectionFamily.line_recovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.line_recovers

/-- info: 'Bogomolov.SectionFamily.line_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.line_complement

/-- info: 'Bogomolov.SectionFamily.line_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.line_middle

/-- info: 'Bogomolov.SectionFamily.line_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.line_triple

/-- info: 'Bogomolov.SectionFamily.line_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.line_degree

/-- info: 'Bogomolov.SectionFamily.line_mean_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.line_mean_bound

/-- info: 'Bogomolov.SectionFamily.line_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.line_endpoint

/-- info: 'Bogomolov.SectionFamily.line_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.line_value

/-- info: 'Bogomolov.arithPowerWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithPowerWeight_pos

/-- info: 'Bogomolov.arithPowerSet_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithPowerSet_infinite

/-- info: 'Bogomolov.ArithPowerCut.exists_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithPowerCut.exists_cut

/-- info: 'Bogomolov.ArithPowerCut.flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithPowerCut.flag

/-- info: 'Bogomolov.ArithPowerCut.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithPowerCut.cost_le

/-- info: 'Bogomolov.ArithPowerCut.eventually_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithPowerCut.eventually_cost

/-- info: 'Bogomolov.geoPeriodize_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriodize_periodic

/-- info: 'Bogomolov.geo_period_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_period_finite

/-- info: 'Bogomolov.geoPeriodize_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriodize_local

/-- info: 'Bogomolov.geoPeriodize_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriodize_smooth

/-- info: 'Bogomolov.geoPeriodize_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriodize_positive

/-- info: 'Bogomolov.geo_periodic_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_periodic_cut

/-- info: 'Bogomolov.geoExp_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_continuous

/-- info: 'Bogomolov.geoExp_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_open

/-- info: 'Bogomolov.geoExp_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_surjective

/-- info: 'Bogomolov.geoExp_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_discrete

/-- info: 'Bogomolov.geoExp_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_covering

/-- info: 'Bogomolov.geoExp_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_strict

/-- info: 'Bogomolov.geoExp_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_lattice

/-- info: 'Bogomolov.geoAddChart_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAddChart_complex

/-- info: 'Bogomolov.geoExp_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_derivative

/-- info: 'Bogomolov.geoExp_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_analytic

/-- info: 'Bogomolov.geoExp_holomorphic_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_holomorphic_zero

/-- info: 'Bogomolov.geoExp_holomorphic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_holomorphic

/-- info: 'Bogomolov.SectionFamily.degree_le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.degree_le_add

/-- info: 'Bogomolov.SectionFamily.projected_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.projected_cost

/-- info: 'Bogomolov.SparseFlag.surface_projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.surface_projected

/-- info: 'Bogomolov.arith_index_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_index_step

/-- info: 'Bogomolov.SectionFamily.line_degree_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.line_degree_step

/-- info: 'Bogomolov.SectionFamily.line_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.line_index

/-- info: 'Bogomolov.arith_power_eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_power_eventual

/-- info: 'Bogomolov.arithPowerBase_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithPowerBase_one_le

/-- info: 'Bogomolov.arithPowerTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithPowerTerm_le

/-- info: 'Bogomolov.arithPowerTerm_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithPowerTerm_diag

/-- info: 'Bogomolov.arithPower_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithPower_select

/-- info: 'Bogomolov.arithPower_eventually_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithPower_eventually_good

/-- info: 'Bogomolov.geoUnitLattice_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUnitLattice_discrete

/-- info: 'Bogomolov.geoUnitLattice_countable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUnitLattice_countable

/-- info: 'Bogomolov.geoUnitCell_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUnitCell_rep

/-- info: 'Bogomolov.geo_lattice_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_lattice_bound

/-- info: 'Bogomolov.geo_lattice_derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_lattice_derivative_bound

/-- info: 'Bogomolov.geoUnitCell_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUnitCell_probability

/-- info: 'Bogomolov.geoPeriodize_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriodize_integral

/-- info: 'Bogomolov.geoPeriodize_shift_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriodize_shift_integral

/-- info: 'Bogomolov.geoUniform_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUniform_apply

/-- info: 'Bogomolov.geoUniform_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUniform_surjective

/-- info: 'Bogomolov.geoUniform_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUniform_dimension

/-- info: 'Bogomolov.geoPeriodicLift_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriodicLift_periodic

/-- info: 'Bogomolov.geoUniform_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUniform_continuous

/-- info: 'Bogomolov.geoUniform_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUniform_covering

/-- info: 'Bogomolov.geoUniform_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUniform_open

/-- info: 'Bogomolov.geoPeriods_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriods_discrete

/-- info: 'Bogomolov.geoPeriodicLift_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriodicLift_closed

/-- info: 'Bogomolov.geoPeriods_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriods_basis

/-- info: 'Bogomolov.geoPeriodBasis_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriodBasis_span

/-- info: 'Bogomolov.geoPeriods_countable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriods_countable

/-- info: 'Bogomolov.geoCell_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCell_bounded

/-- info: 'Bogomolov.geoCell_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCell_measurable

/-- info: 'Bogomolov.geoCell_fundamental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCell_fundamental

/-- info: 'Bogomolov.geoCell_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCell_volume

/-- info: 'Bogomolov.geoVec_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoVec_zero

/-- info: 'Bogomolov.geoExpChart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExpChart_zero

/-- info: 'Bogomolov.geoExpChart_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExpChart_strict

/-- info: 'Bogomolov.geoLogChart_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLogChart_left

/-- info: 'Bogomolov.geoLogChart_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLogChart_zero

/-- info: 'Bogomolov.geoLogChart_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLogChart_right

/-- info: 'Bogomolov.geoLogChart_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLogChart_strict

/-- info: 'Bogomolov.geoLogChart_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLogChart_analytic

/-- info: 'Bogomolov.geoLog_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLog_zero

/-- info: 'Bogomolov.geoLog_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLog_continuous

/-- info: 'Bogomolov.geoLog_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLog_exp

/-- info: 'Bogomolov.geoExp_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_log

/-- info: 'Bogomolov.ProjectiveMetricModel.cover_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.cover_quotient

/-- info: 'Bogomolov.ProjectiveMetricModel.cover_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.cover_eq

/-- info: 'Bogomolov.ProjectiveMetricModel.descendWeight_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.descendWeight_cover

/-- info: 'Bogomolov.ProjectiveMetricModel.descendWeight_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.descendWeight_continuous

/-- info: 'Bogomolov.ProjectiveMetricModel.periodic_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.periodic_unit

/-- info: 'Bogomolov.SectionFamily.split_curve_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.split_curve_degree

/-- info: 'Bogomolov.arith_outer_locus_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_outer_locus_mean

/-- info: 'Bogomolov.arith_outer_locus_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_outer_locus_volume

/-- info: 'Bogomolov.SectionFamily.split_curve_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.split_curve_volume

/-- info: 'Bogomolov.ArithPowerCut.norm_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithPowerCut.norm_coeff

/-- info: 'Bogomolov.ArithPowerCut.eval_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithPowerCut.eval_map

/-- info: 'Bogomolov.ArithPowerCut.term_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithPowerCut.term_norm

/-- info: 'Bogomolov.arith_power_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_power_triangle

/-- info: 'Bogomolov.arith_power_dominate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_power_dominate

/-- info: 'Bogomolov.ArithPowerCut.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithPowerCut.upper

/-- info: 'Bogomolov.ArithPowerCut.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithPowerCut.lower

/-- info: 'Bogomolov.geo_archimedean_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_archimedean_group

/-- info: 'Bogomolov.geo_archimedean_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_archimedean_cover

/-- info: 'Bogomolov.geo_archimedean_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_archimedean_regular

/-- info: 'Bogomolov.geoUniform_injective_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoUniform_injective_radius

/-- info: 'Bogomolov.geo_period_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_period_ball

/-- info: 'Bogomolov.geo_weighted_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_weighted_upper

/-- info: 'Bogomolov.GeoChart.inLie_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.inLie_zero

/-- info: 'Bogomolov.GeoChart.inLie_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.inLie_analytic

/-- info: 'Bogomolov.GeoChart.exp_inLie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.exp_inLie

/-- info: 'Bogomolov.GeoChart.inLie_lift_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.inLie_lift_mem

/-- info: 'Bogomolov.GeoChart.inLie_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.inLie_vector

/-- info: 'Bogomolov.geoExpLift_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExpLift_eq

/-- info: 'Bogomolov.geoExpLift_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExpLift_analytic

/-- info: 'Bogomolov.geoExpLift_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExpLift_spec

/-- info: 'Bogomolov.metricDerivative_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDerivative_limit

/-- info: 'Bogomolov.metricLog_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLog_analytic

/-- info: 'Bogomolov.metricAnalyticLift_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricAnalyticLift_exp

/-- info: 'Bogomolov.metricAnalyticLift_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricAnalyticLift_unique

/-- info: 'Bogomolov.QuarticLift.section_submean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.QuarticLift.section_submean

/-- info: 'Bogomolov.ProjectiveMetricModel.cover_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.cover_lift

/-- info: 'Bogomolov.ProjectiveMetricModel.arch_submean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.arch_submean

/-- info: 'Bogomolov.SparseFlag.square_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.square_cost

/-- info: 'Bogomolov.SparseFlag.curve_square_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.curve_square_cost

/-- info: 'Bogomolov.SparseFlag.horizontal_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.horizontal_cost

/-- info: 'Bogomolov.GeoHolomorphic.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoHolomorphic.pair

/-- info: 'Bogomolov.geoExp_compact_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_compact_cover

/-- info: 'Bogomolov.geo_holomorphic_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_holomorphic_graph

/-- info: 'Bogomolov.geo_linear_torus_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_linear_torus_graph

/-- info: 'Bogomolov.geoScale_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoScale_derivative

/-- info: 'Bogomolov.geoOrigin_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoOrigin_coord

/-- info: 'Bogomolov.metric_analytic_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_analytic_poly

/-- info: 'Bogomolov.PolarizedModel.defect_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.defect_unit

/-- info: 'Bogomolov.SparseFlag.square_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.square_volume

/-- info: 'Bogomolov.SparseFlag.curve_square_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.curve_square_volume

/-- info: 'Bogomolov.SparseFlag.horizontal_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SparseFlag.horizontal_volume

/-- info: 'Bogomolov.geo_torsion_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_torsion_finite

/-- info: 'Bogomolov.geo_torsion_lifts_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_torsion_lifts_dense

/-- info: 'Bogomolov.geo_torsion_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_torsion_dense

/-- info: 'Bogomolov.geoRep_shift_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRep_shift_derivative

/-- info: 'Bogomolov.geoVec_shift_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoVec_shift_derivative

/-- info: 'Bogomolov.geoLog_shift_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLog_shift_derivative

/-- info: 'Bogomolov.GeoChart.inLie_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.inLie_curve

/-- info: 'Bogomolov.GeoChart.inLie_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.inLie_derivative

/-- info: 'Bogomolov.metric_bump_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_bump_zero

/-- info: 'Bogomolov.metric_bump_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_bump_mass

/-- info: 'Bogomolov.metric_bump_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_bump_even

/-- info: 'Bogomolov.metric_bump_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_bump_smooth

/-- info: 'Bogomolov.metric_bump_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_bump_defect

/-- info: 'Bogomolov.localDefect_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.localDefect_smooth

/-- info: 'Bogomolov.metricTangentMap_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTangentMap_exp

/-- info: 'Bogomolov.metricTangentMap_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTangentMap_unique

/-- info: 'Bogomolov.metricTangentMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTangentMap_id

/-- info: 'Bogomolov.metricTangentMap_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTangentMap_add

/-- info: 'Bogomolov.metricTangentMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTangentMap_comp

/-- info: 'Bogomolov.metricTangentMap_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTangentMap_equivalence

/-- info: 'Bogomolov.metricAlgebraic_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricAlgebraic_analytic

/-- info: 'Bogomolov.RigidHom.algebraicAtZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.RigidHom.algebraicAtZero

/-- info: 'Bogomolov.SectionFamily.relative_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.relative_index

/-- info: 'Bogomolov.SectionFamily.relative_index_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.relative_index_ratio

/-- info: 'Bogomolov.geo_germ_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_germ_finite

/-- info: 'Bogomolov.GeoExtension.embed_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.embed_injective

/-- info: 'Bogomolov.GeoExtension.embedPair_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.embedPair_injective

/-- info: 'Bogomolov.GeoExtension.torsion_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.torsion_lifts

/-- info: 'Bogomolov.GeoExtension.graph_torsion_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.graph_torsion_closure

/-- info: 'Bogomolov.geoPlaneCoord_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPlaneCoord_vector

/-- info: 'Bogomolov.GeoChart.graph_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.graph_zero

/-- info: 'Bogomolov.GeoChart.graph_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.graph_analytic

/-- info: 'Bogomolov.GeoChart.graph_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.graph_derivative

/-- info: 'Bogomolov.GeoChart.graph_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.graph_mem

/-- info: 'Bogomolov.GeoChart.graph_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.graph_covers

/-- info: 'Bogomolov.metricFrame.near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFrame.near

/-- info: 'Bogomolov.metricFrame.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFrame.valid

/-- info: 'Bogomolov.metricFrame.class_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFrame.class_eq

/-- info: 'Bogomolov.metricFrame.green_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFrame.green_continuous

/-- info: 'Bogomolov.metric_unit_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_unit_smooth

/-- info: 'Bogomolov.metricFrame.green_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFrame.green_smooth

/-- info: 'Bogomolov.PolarizedModel.section_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.section_smooth

/-- info: 'Bogomolov.ProjectiveMetricModel.arch_log_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.arch_log_smooth

/-- info: 'Bogomolov.ProjectiveMetricModel.arch_frame_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.arch_frame_smooth

/-- info: 'Bogomolov.sectionFamily_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionFamily_set

/-- info: 'Bogomolov.LocalGaugeTest.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LocalGaugeTest.index

/-- info: 'Bogomolov.SectionFamily.relative_gauge_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.relative_gauge_index

/-- info: 'Bogomolov.LocalGaugeTest.of_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.LocalGaugeTest.of_change

/-- info: 'Bogomolov.GeoExtension.embedPair_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.embedPair_coords

/-- info: 'Bogomolov.GeoExtension.pair_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.pair_over

/-- info: 'Bogomolov.GeoExtension.embedPair_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.embedPair_continuous

/-- info: 'Bogomolov.GeoExtension.relation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.relation_iff

/-- info: 'Bogomolov.GeoExtension.relation_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.relation_preimage

/-- info: 'Bogomolov.GeoExtension.relation_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.relation_graph

/-- info: 'Bogomolov.GeoExtension.relation_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.relation_integral

/-- info: 'Bogomolov.geoCycle_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_periodic

/-- info: 'Bogomolov.geoCycle_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_cell

/-- info: 'Bogomolov.geoCycle_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_mem

/-- info: 'Bogomolov.geoCycle_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_density

/-- info: 'Bogomolov.geoCycle_local_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_local_bounds

/-- info: 'Bogomolov.geo_bilipschitz_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_bilipschitz_on

/-- info: 'Bogomolov.geoExpRep_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExpRep_analytic

/-- info: 'Bogomolov.geoExpRep_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExpRep_injective

/-- info: 'Bogomolov.geoLocalRep_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLocalRep_center

/-- info: 'Bogomolov.geoLocalRep_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLocalRep_metric

/-- info: 'Bogomolov.geoLocalRep_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLocalRep_eventually

/-- info: 'Bogomolov.metric_affine_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_affine_hessian

/-- info: 'Bogomolov.metricLine_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLine_apply

/-- info: 'Bogomolov.leviPair_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviPair_laplacian

/-- info: 'Bogomolov.leviPair_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviPair_symmetric

/-- info: 'Bogomolov.leviPair_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviPair_rotate

/-- info: 'Bogomolov.leviPair_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviPair_neg

/-- info: 'Bogomolov.leviPair_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviPair_add

/-- info: 'Bogomolov.leviPair_polarize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviPair_polarize

/-- info: 'Bogomolov.GeoExtension.embedPair_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.embedPair_nonzero

/-- info: 'Bogomolov.GeoExtension.relation_reflect_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.relation_reflect_integral

/-- info: 'Bogomolov.GeoExtension.specialize_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.specialize_graph

/-- info: 'Bogomolov.GeoExtension.descend_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.descend_end

/-- info: 'Bogomolov.GeoExtension.lift_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.lift_map

/-- info: 'Bogomolov.GeoExtension.pair_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.pair_lift

/-- info: 'Bogomolov.GeoExtension.specialize_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.specialize_pair

/-- info: 'Bogomolov.GeoExtension.map_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.map_over

/-- info: 'Bogomolov.geo_locus_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_locus_strict

/-- info: 'Bogomolov.geo_reducible_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_reducible_split

/-- info: 'Bogomolov.geo_closed_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_closed_induction

/-- info: 'Bogomolov.geoBad_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoBad_closed

/-- info: 'Bogomolov.geoBad_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoBad_subset

/-- info: 'Bogomolov.geoBad_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoBad_union

/-- info: 'Bogomolov.geoBad_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoBad_strict

/-- info: 'Bogomolov.geoBad_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoBad_dim

/-- info: 'Bogomolov.metric_line_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_line_smooth

/-- info: 'Bogomolov.metric_defect_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_defect_laplacian

/-- info: 'Bogomolov.metric_defect_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_defect_harmonic

/-- info: 'Bogomolov.metric_levi_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_levi_equal

/-- info: 'Bogomolov.metricFrame.levi_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFrame.levi_invariant

/-- info: 'Bogomolov.metricTaylor_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTaylor_estimate

/-- info: 'Bogomolov.metricDiscGauge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiscGauge_zero

/-- info: 'Bogomolov.metricDiscGauge_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiscGauge_analytic

/-- info: 'Bogomolov.metricDiscGauge_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiscGauge_split

/-- info: 'Bogomolov.metricDiscGauge_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiscGauge_bound

/-- info: 'Bogomolov.GeoExtension.extendEnd_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.extendEnd_embed

/-- info: 'Bogomolov.GeoExtension.extendEnd_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.extendEnd_graph

/-- info: 'Bogomolov.GeoExtension.holomorphic_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.holomorphic_end

/-- info: 'Bogomolov.geo_linear_holomorphic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_linear_holomorphic

/-- info: 'Bogomolov.GeoExtension.periodic_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.periodic_end

/-- info: 'Bogomolov.geoAreaFactor_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAreaFactor_ne

/-- info: 'Bogomolov.geo_hausdorff_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_hausdorff_above

/-- info: 'Bogomolov.geo_local_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_local_null

/-- info: 'Bogomolov.geo_regular_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_regular_null

/-- info: 'Bogomolov.geo_hausdorff_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_hausdorff_dimension

/-- info: 'Bogomolov.geo_proper_subset_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_proper_subset_null

/-- info: 'Bogomolov.geoCycle_regular_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_regular_ae

/-- info: 'Bogomolov.metric_affine_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_affine_analytic

/-- info: 'Bogomolov.metric_line_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_line_laplacian

/-- info: 'Bogomolov.leviPair_log_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviPair_log_correction

/-- info: 'Bogomolov.metricOriginFrame_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOriginFrame_spec

/-- info: 'Bogomolov.canonicalLevi_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_frame

/-- info: 'Bogomolov.metricPotential_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPotential_smooth

/-- info: 'Bogomolov.metricPotential_levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPotential_levi

/-- info: 'Bogomolov.metricPotential_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPotential_laplacian

/-- info: 'Bogomolov.metricLocalSection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLocalSection_eq

/-- info: 'Bogomolov.metricLocalSection_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLocalSection_nonzero

/-- info: 'Bogomolov.metric_nonzero_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_nonzero_near

/-- info: 'Bogomolov.metricPolar_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPolar_point

/-- info: 'Bogomolov.metricPolar_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPolar_continuous

/-- info: 'Bogomolov.metricPolar_angular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPolar_angular

/-- info: 'Bogomolov.metricPolar_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPolar_disk

/-- info: 'Bogomolov.metricPolar_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPolar_mean

/-- info: 'Bogomolov.metricPolar_submean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPolar_submean

/-- info: 'Bogomolov.metricPolar_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPolar_gaussian

/-- info: 'Bogomolov.geoExp_no_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoExp_no_line

/-- info: 'Bogomolov.geo_sub_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_sub_dimension

/-- info: 'Bogomolov.geo_end_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_end_linear

/-- info: 'Bogomolov.geoRepEnd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRepEnd_spec

/-- info: 'Bogomolov.geoRepEnd_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRepEnd_periods

/-- info: 'Bogomolov.metricSolution.map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSolution.map_iff

/-- info: 'Bogomolov.metricSolution.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSolution.scale

/-- info: 'Bogomolov.MetricEndSolution.map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricEndSolution.map_iff

/-- info: 'Bogomolov.MetricEndSolution.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricEndSolution.scale

/-- info: 'Bogomolov.MetricEndSolution.over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricEndSolution.over

/-- info: 'Bogomolov.MetricEndSolution.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricEndSolution.unique

/-- info: 'Bogomolov.geoArea_haar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoArea_haar

/-- info: 'Bogomolov.geo_projection_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_rank

/-- info: 'Bogomolov.geo_slice_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_slice_projection

/-- info: 'Bogomolov.geo_coordinate_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_coordinate_mass

/-- info: 'Bogomolov.metric_harmonic_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_harmonic_minimum

/-- info: 'Bogomolov.metric_laplacian_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_laplacian_norm_sq

/-- info: 'Bogomolov.metric_minimum_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_minimum_rigidity

/-- info: 'Bogomolov.metricDiskSquare_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiskSquare_nonneg

/-- info: 'Bogomolov.metricDiskSquare_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiskSquare_continuous

/-- info: 'Bogomolov.metricDiskGaugeSection_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiskGaugeSection_analytic

/-- info: 'Bogomolov.metricDiskGaugeSection_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiskGaugeSection_norm

/-- info: 'Bogomolov.metricDiskGaugeSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiskGaugeSection_zero

/-- info: 'Bogomolov.metricDiskGaugeSection_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiskGaugeSection_le

/-- info: 'Bogomolov.metricDisk_integral_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDisk_integral_lower

/-- info: 'Bogomolov.metricDisk_eventual_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDisk_eventual_lower

/-- info: 'Bogomolov.metricDisk_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDisk_sharp

/-- info: 'Bogomolov.GeoExtension.end_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.end_iff

/-- info: 'Bogomolov.geoAlgEnd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAlgEnd_eq

/-- info: 'Bogomolov.geoAlgEnd_toEndRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAlgEnd_toEndRing

/-- info: 'Bogomolov.metric_adjoin_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_adjoin_unique

/-- info: 'Bogomolov.MetricEndSolution.rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricEndSolution.rational

/-- info: 'Bogomolov.geo_regular_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_regular_measurable

/-- info: 'Bogomolov.geoCycle_regular_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_regular_measure

/-- info: 'Bogomolov.geoCycle_patch_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_patch_bound

/-- info: 'Bogomolov.geoCycle_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_growth

/-- info: 'Bogomolov.geoCycle_finite_compacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_finite_compacts

/-- info: 'Bogomolov.geoCycle_cell_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_cell_finite

/-- info: 'Bogomolov.metricVector_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricVector_ne

/-- info: 'Bogomolov.metricVector_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricVector_coord

/-- info: 'Bogomolov.metricLinearSection_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLinearSection_homogeneous

/-- info: 'Bogomolov.metricVector_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricVector_inner

/-- info: 'Bogomolov.metricVector_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricVector_separates

/-- info: 'Bogomolov.metricVector_mass_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricVector_mass_continuous

/-- info: 'Bogomolov.metricLinearSection_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLinearSection_value

/-- info: 'Bogomolov.metric_peak_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_peak_section

/-- info: 'Bogomolov.GeoExtension.complexEnd_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.complexEnd_unique

/-- info: 'Bogomolov.GeoExtension.complexEnd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.complexEnd_spec

/-- info: 'Bogomolov.GeoExtension.archEnd_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archEnd_apply

/-- info: 'Bogomolov.GeoExtension.archEnd_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archEnd_injective

/-- info: 'Bogomolov.GeoExtension.archEnd_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archEnd_image

/-- info: 'Bogomolov.metricFraction_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFraction_zero

/-- info: 'Bogomolov.MetricFraction.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricFraction.add

/-- info: 'Bogomolov.MetricFraction.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricFraction.inv

/-- info: 'Bogomolov.MetricFraction.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricFraction.mul

/-- info: 'Bogomolov.metricFraction_adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFraction_adjoin

/-- info: 'Bogomolov.metricFraction_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFraction_common

/-- info: 'Bogomolov.geo_character_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_character_coordinate

/-- info: 'Bogomolov.geo_analytic_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_analytic_dense

/-- info: 'Bogomolov.geo_analytic_regular_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_analytic_regular_dense

/-- info: 'Bogomolov.geoLift_regular_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLift_regular_dense

/-- info: 'Bogomolov.geoCycle_density_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_density_dense

/-- info: 'Bogomolov.geoCycle_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_support

/-- info: 'Bogomolov.metric_disc_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_disc_constant

/-- info: 'Bogomolov.metric_disc_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_disc_rigidity

/-- info: 'Bogomolov.canonicalLevi_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_pos

/-- info: 'Bogomolov.metricGeneric_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGeneric_filter

/-- info: 'Bogomolov.GeoAlgebraicEnd.diagonal_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoAlgebraicEnd.diagonal_irreducible

/-- info: 'Bogomolov.metricEndInput_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndInput_solution

/-- info: 'Bogomolov.metricEndInput_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndInput_fraction

/-- info: 'Bogomolov.metricEndInput_numerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndInput_numerators

/-- info: 'Bogomolov.geoProjTrace_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProjTrace_sum

/-- info: 'Bogomolov.geoProjTrace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProjTrace_bound

/-- info: 'Bogomolov.geoProjTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProjTrace_zero

/-- info: 'Bogomolov.geoProjTrace_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProjTrace_sub

/-- info: 'Bogomolov.geoTangentialDiv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangentialDiv_bound

/-- info: 'Bogomolov.geoTangentialDiv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangentialDiv_zero

/-- info: 'Bogomolov.geoTangentialDiv_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangentialDiv_sub

/-- info: 'Bogomolov.geoLiftPlane_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLiftPlane_measurable

/-- info: 'Bogomolov.geoTangentialDiv_aemeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangentialDiv_aemeasurable

/-- info: 'Bogomolov.geoTangentialDiv_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangentialDiv_integrable

/-- info: 'Bogomolov.canonicalLevi_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_add

/-- info: 'Bogomolov.canonicalLevi_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_smul

/-- info: 'Bogomolov.canonicalLevi_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_zero

/-- info: 'Bogomolov.canonicalLevi_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_neg

/-- info: 'Bogomolov.canonicalLevi_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_rotate

/-- info: 'Bogomolov.canonicalLevi_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_complex

/-- info: 'Bogomolov.metricOmega_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOmega_rotate

/-- info: 'Bogomolov.metricOmega_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOmega_mixed

/-- info: 'Bogomolov.metricHermitian_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHermitian_add

/-- info: 'Bogomolov.metricHermitian_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHermitian_smul

/-- info: 'Bogomolov.canonicalLevi_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_symm

/-- info: 'Bogomolov.metricOmega_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOmega_skew

/-- info: 'Bogomolov.metricOmega_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOmega_self

/-- info: 'Bogomolov.metricOmega_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOmega_pos

/-- info: 'Bogomolov.metricHermitian_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHermitian_symm

/-- info: 'Bogomolov.canonicalLevi_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_nonneg

/-- info: 'Bogomolov.canonicalLevi_definite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_definite

/-- info: 'Bogomolov.metricGeneric_biseries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGeneric_biseries

/-- info: 'Bogomolov.metricEnd_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEnd_rational

/-- info: 'Bogomolov.metricSeriesAt.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSeriesAt.trans

/-- info: 'Bogomolov.metricSeriesAt.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSeriesAt.pull

/-- info: 'Bogomolov.metric_translation_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_translation_regular

/-- info: 'Bogomolov.metricEnd_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEnd_regular

/-- info: 'Bogomolov.geo_measurable_list_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_measurable_list_frame

/-- info: 'Bogomolov.geo_measurable_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_measurable_frame

/-- info: 'Bogomolov.geoLift_frame_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLift_frame_exists

/-- info: 'Bogomolov.GeoChart.inverseGraph_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.inverseGraph_zero

/-- info: 'Bogomolov.GeoChart.inverseGraph_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.inverseGraph_analytic

/-- info: 'Bogomolov.GeoChart.graph_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.graph_inverse

/-- info: 'Bogomolov.geoLift_range_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLift_range_le

/-- info: 'Bogomolov.geoLift_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLift_range

/-- info: 'Bogomolov.metric_core_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_core_coordinates

/-- info: 'Bogomolov.canonicalRealCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalRealCoordinates

/-- info: 'Bogomolov.canonicalComplexCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalComplexCoordinates

/-- info: 'Bogomolov.canonicalCoordinates_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalCoordinates_inner

/-- info: 'Bogomolov.tangentRotation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.tangentRotation_apply

/-- info: 'Bogomolov.canonicalRotation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalRotation_apply

/-- info: 'Bogomolov.canonicalRotation_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalRotation_sq

/-- info: 'Bogomolov.canonicalRotation_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalRotation_area

/-- info: 'Bogomolov.geoPairFrame_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairFrame_measurable

/-- info: 'Bogomolov.geo_paired_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_paired_list

/-- info: 'Bogomolov.geo_paired_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_paired_frame

/-- info: 'Bogomolov.geo_complex_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_complex_hessian

/-- info: 'Bogomolov.geoHermitian_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoHermitian_complex

/-- info: 'Bogomolov.geoImag_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoImag_apply

/-- info: 'Bogomolov.geoImag_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoImag_square

/-- info: 'Bogomolov.geoImag_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoImag_preserves

/-- info: 'Bogomolov.geoPlaneImag_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPlaneImag_square

/-- info: 'Bogomolov.geoPlaneImag_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPlaneImag_coord

/-- info: 'Bogomolov.geoImag_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoImag_inner

/-- info: 'Bogomolov.metric_log_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_log_derivative

/-- info: 'Bogomolov.metricConnection_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricConnection_change

/-- info: 'Bogomolov.metricConnection_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricConnection_derivative

/-- info: 'Bogomolov.metricConnection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricConnection_apply

/-- info: 'Bogomolov.metricConnection_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricConnection_contDiff

/-- info: 'Bogomolov.metricConnection_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricConnection_curl

/-- info: 'Bogomolov.GeoChart.graph_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.graph_complex

/-- info: 'Bogomolov.GeoChart.graph_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoChart.graph_flux

/-- info: 'Bogomolov.geo_complex_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_complex_smul

/-- info: 'Bogomolov.geoConjEnd_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoConjEnd_apply

/-- info: 'Bogomolov.geoConjEnd_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoConjEnd_image

/-- info: 'Bogomolov.GeoExtension.realEnd_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.realEnd_apply

/-- info: 'Bogomolov.GeoExtension.realEnd_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.realEnd_image

/-- info: 'Bogomolov.metricChart_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChart_open

/-- info: 'Bogomolov.metricChart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChart_cover

/-- info: 'Bogomolov.metricCoordinate_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCoordinate_periodic

/-- info: 'Bogomolov.metricTransition_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTransition_analytic

/-- info: 'Bogomolov.metricChartPotential_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartPotential_periodic

/-- info: 'Bogomolov.metricChartForm_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartForm_periodic

/-- info: 'Bogomolov.metricChartPotential_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartPotential_smooth

/-- info: 'Bogomolov.metricChartPotential_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartPotential_eq

/-- info: 'Bogomolov.metricChartPotential_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartPotential_change

/-- info: 'Bogomolov.metricChartForm_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartForm_change

/-- info: 'Bogomolov.metricChartForm_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartForm_contDiff

/-- info: 'Bogomolov.metricChartForm_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartForm_curl

/-- info: 'Bogomolov.GeoLiftPatch.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoLiftPatch.smooth

/-- info: 'Bogomolov.geo_complex_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_complex_patch

/-- info: 'Bogomolov.geo_window_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_window_divergence

/-- info: 'Bogomolov.geo_patch_stokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_patch_stokes

/-- info: 'Bogomolov.geo_local_stokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_local_stokes

/-- info: 'Bogomolov.metric_transport_ode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_transport_ode

/-- info: 'Bogomolov.metricEdgeChart.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEdgeChart.start

/-- info: 'Bogomolov.metricEdgeChart.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEdgeChart.finish

/-- info: 'Bogomolov.metricEdgeChart.transport_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEdgeChart.transport_ne

/-- info: 'Bogomolov.metric_real_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_real_segment

/-- info: 'Bogomolov.metricEdgeChart.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEdgeChart.integrable

/-- info: 'Bogomolov.metricEdgeChart.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEdgeChart.transition

/-- info: 'Bogomolov.metricChartTransport_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartTransport_eq

/-- info: 'Bogomolov.geoRegular_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRegular_nonempty

/-- info: 'Bogomolov.geo_dissection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_dissection

/-- info: 'Bogomolov.geo_cut_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cut_support

/-- info: 'Bogomolov.geo_local_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_local_vanishing

/-- info: 'Bogomolov.geoFirstVariation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoFirstVariation_zero

/-- info: 'Bogomolov.geoFirstVariation_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoFirstVariation_sub

/-- info: 'Bogomolov.geo_off_bad_stokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_off_bad_stokes

/-- info: 'Bogomolov.metricTransport_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTransport_ne

/-- info: 'Bogomolov.metricTransport_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTransport_chart

/-- info: 'Bogomolov.metricEdgeChart_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEdgeChart_translate

/-- info: 'Bogomolov.metricChartTransport_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartTransport_translate

/-- info: 'Bogomolov.metricTransport_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTransport_translate

/-- info: 'Bogomolov.geoCell_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCell_unique

/-- info: 'Bogomolov.geoCell_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCell_bijOn

/-- info: 'Bogomolov.geoCell_dissection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCell_dissection

/-- info: 'Bogomolov.geoCycle_restrict_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_restrict_regular

/-- info: 'Bogomolov.geoCutError_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCutError_mul

/-- info: 'Bogomolov.geo_cut_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cut_field

/-- info: 'Bogomolov.geo_cut_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cut_single

/-- info: 'Bogomolov.geo_cut_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cut_finite

/-- info: 'Bogomolov.metric_square_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_square_integral

/-- info: 'Bogomolov.metricBox_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBox_deriv

/-- info: 'Bogomolov.metricBox_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBox_first

/-- info: 'Bogomolov.metricBox_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBox_second

/-- info: 'Bogomolov.metricBoxChart.edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBoxChart.edges

/-- info: 'Bogomolov.metricBoxChart.stokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBoxChart.stokes

/-- info: 'Bogomolov.metricChartTransport_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartTransport_concat

/-- info: 'Bogomolov.metricBoxChart.flat_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBoxChart.flat_relation

/-- info: 'Bogomolov.metricOmega_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOmega_real_smul

/-- info: 'Bogomolov.metricCurvature_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCurvature_nsmul

/-- info: 'Bogomolov.GeoDissection.mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoDissection.mapsTo

/-- info: 'Bogomolov.GeoDissection.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoDissection.unique

/-- info: 'Bogomolov.geoParam_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoParam_rank

/-- info: 'Bogomolov.GeoDissection.lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoDissection.lintegral

/-- info: 'Bogomolov.GeoDissection.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoDissection.integral

/-- info: 'Bogomolov.GeoDissection.cell_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoDissection.cell_volume

/-- info: 'Bogomolov.geoCutCost_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCutCost_integrable

/-- info: 'Bogomolov.geoCutCost_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCutCost_integral

/-- info: 'Bogomolov.geo_cut_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cut_variation

/-- info: 'Bogomolov.geo_test_cut_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_test_cut_support

/-- info: 'Bogomolov.geo_test_local_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_test_local_vanishing

/-- info: 'Bogomolov.geo_test_cut_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_test_cut_derivative

/-- info: 'Bogomolov.metric_cyclic_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_cyclic_product

/-- info: 'Bogomolov.metric_grid_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_grid_cancel

/-- info: 'Bogomolov.metricGrid_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGrid_fst

/-- info: 'Bogomolov.metricGrid_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGrid_snd

/-- info: 'Bogomolov.metricGrid_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGrid_box

/-- info: 'Bogomolov.metricGrid_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGrid_dist

/-- info: 'Bogomolov.metric_fine_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_fine_grid

/-- info: 'Bogomolov.metric_period_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_period_transport

/-- info: 'Bogomolov.metricOmega_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOmega_integral

/-- info: 'Bogomolov.geo_gram_operator_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_gram_operator_det

/-- info: 'Bogomolov.geo_complex_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_complex_jacobian

/-- info: 'Bogomolov.geo_complex_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_complex_area

/-- info: 'Bogomolov.geo_avoid_bad_by_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_avoid_bad_by_cutoff

/-- info: 'Bogomolov.geo_singular_stokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_singular_stokes

/-- info: 'Bogomolov.geo_stokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_stokes

/-- info: 'Bogomolov.metric_gram_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_gram_matrix

/-- info: 'Bogomolov.metric_gram_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_gram_rotation

/-- info: 'Bogomolov.metric_cell_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_cell_volume

/-- info: 'Bogomolov.metric_cell_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_cell_square

/-- info: 'Bogomolov.metric_period_pair_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_period_pair_integral

/-- info: 'Bogomolov.metric_period_basis_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_period_basis_mem

/-- info: 'Bogomolov.metric_period_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_period_area

/-- info: 'Bogomolov.metric_period_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_period_matrix

/-- info: 'Bogomolov.geo_real_inner_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_real_inner_unique

/-- info: 'Bogomolov.geoParam_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoParam_inner

/-- info: 'Bogomolov.geoComplexGram_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoComplexGram_area

/-- info: 'Bogomolov.GeoLiftPatch.holomorphic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoLiftPatch.holomorphic

/-- info: 'Bogomolov.GeoLiftPatch.complex_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoLiftPatch.complex_injective

/-- info: 'Bogomolov.GeoDissection.period_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoDissection.period_unique

/-- info: 'Bogomolov.GeoDissection.complex_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoDissection.complex_volume

/-- info: 'Bogomolov.GeoCurrent.test_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoCurrent.test_zero

/-- info: 'Bogomolov.GeoCurrent.off_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoCurrent.off_support

/-- info: 'Bogomolov.GeoCurrent.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoCurrent.integrable

/-- info: 'Bogomolov.GeoCurrent.test_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoCurrent.test_sub

/-- info: 'Bogomolov.GeoCurrent.local_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoCurrent.local_zero

/-- info: 'Bogomolov.geoProjTrace_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProjTrace_finset

/-- info: 'Bogomolov.geoPeriodize_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriodize_cut

/-- info: 'Bogomolov.geoTangentialDiv_periodize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangentialDiv_periodize

/-- info: 'Bogomolov.geoFirstVariation_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoFirstVariation_cell

/-- info: 'Bogomolov.geo_period_stokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_period_stokes

/-- info: 'Bogomolov.geoProjTrace_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProjTrace_basis

/-- info: 'Bogomolov.geoProjTrace_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProjTrace_orthonormal

/-- info: 'Bogomolov.geoChosenFrame_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoChosenFrame_spec

/-- info: 'Bogomolov.geo_stationary_of_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_stationary_of_frame

/-- info: 'Bogomolov.geoCycle_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_stationary

/-- info: 'Bogomolov.geoCycle_ball_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_ball_lower

/-- info: 'Bogomolov.metric_pivot_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_pivot_reindex

/-- info: 'Bogomolov.metric_alternating_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_alternating_diagonal

/-- info: 'Bogomolov.metric_alternating_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_alternating_inverse

/-- info: 'Bogomolov.metric_alternating_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_alternating_schur

/-- info: 'Bogomolov.metric_alternating_rational_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_alternating_rational_det

/-- info: 'Bogomolov.metric_alternating_integer_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_alternating_integer_det

/-- info: 'Bogomolov.geoParamJ_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoParamJ_square

/-- info: 'Bogomolov.geoParam_real_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoParam_real_inner

/-- info: 'Bogomolov.geoParam_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoParam_orthonormal

/-- info: 'Bogomolov.geoParamBasis_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoParamBasis_apply

/-- info: 'Bogomolov.geoParamBasis_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoParamBasis_pair

/-- info: 'Bogomolov.geoPairMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairMap_apply

/-- info: 'Bogomolov.geoPairMap_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairMap_range

/-- info: 'Bogomolov.geoPairMap_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairMap_complex

/-- info: 'Bogomolov.metric_span_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_span_basis

/-- info: 'Bogomolov.metricPlaneFactor_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPlaneFactor_continuous

/-- info: 'Bogomolov.metricPlaneFactor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPlaneFactor_nonneg

/-- info: 'Bogomolov.metricPlaneFactor_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPlaneFactor_basis

/-- info: 'Bogomolov.metricPlaneFactor_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPlaneFactor_span

/-- info: 'Bogomolov.metricJacobian_isometric_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJacobian_isometric_basis

/-- info: 'Bogomolov.metricPlaneFactor_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPlaneFactor_composition

/-- info: 'Bogomolov.GeoCurrent.cut_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoCurrent.cut_bound

/-- info: 'Bogomolov.GeoCurrent.remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoCurrent.remove

/-- info: 'Bogomolov.geoCycle_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_univ

/-- info: 'Bogomolov.geoMass_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoMass_univ

/-- info: 'Bogomolov.geoMass_univ_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoMass_univ_pos

/-- info: 'Bogomolov.geoCycle_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_nonzero

/-- info: 'Bogomolov.geoCycle_cell_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_cell_nonzero

/-- info: 'Bogomolov.geoMass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoMass_pos

/-- info: 'Bogomolov.geo_cycle_lap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cycle_lap

/-- info: 'Bogomolov.geo_cycle_ball_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cycle_ball_real

/-- info: 'Bogomolov.geo_cycle_mean_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cycle_mean_value

/-- info: 'Bogomolov.metric_covolume_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_covolume_integer

/-- info: 'Bogomolov.metric_covolume_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_covolume_lower

/-- info: 'Bogomolov.metricPeriodVolume_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPeriodVolume_integer

/-- info: 'Bogomolov.metricPeriodVolume_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPeriodVolume_lower

/-- info: 'Bogomolov.archTangent_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archTangent_dimension

/-- info: 'Bogomolov.ProjectiveMetricModel.arch_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.arch_coordinates

/-- info: 'Bogomolov.ProjectiveMetricModel.archAxes_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.archAxes_inner

/-- info: 'Bogomolov.ProjectiveMetricModel.rotation_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.rotation_sq

/-- info: 'Bogomolov.ProjectiveMetricModel.period_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.period_pair

/-- info: 'Bogomolov.ProjectiveMetricModel.covolume_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.covolume_integer

/-- info: 'Bogomolov.ProjectiveMetricModel.rotation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.rotation_apply

/-- info: 'Bogomolov.ProjectiveMetricModel.curvature_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.curvature_coordinates

/-- info: 'Bogomolov.ProjectiveMetricModel.curvature_form_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.curvature_form_coordinates

/-- info: 'Bogomolov.geoRowsMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRowsMap_apply

/-- info: 'Bogomolov.geoRowsMap_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRowsMap_entry

/-- info: 'Bogomolov.geoRowsMap_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRowsMap_matrix

/-- info: 'Bogomolov.geoRowsMap_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRowsMap_det

/-- info: 'Bogomolov.geoRowMatrix_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRowMatrix_update

/-- info: 'Bogomolov.geoRowTest_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRowTest_chain

/-- info: 'Bogomolov.metricArea_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricArea_ae

/-- info: 'Bogomolov.metricArea_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricArea_image

/-- info: 'Bogomolov.geo_current_stokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_current_stokes

/-- info: 'Bogomolov.geo_current_periodize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_current_periodize

/-- info: 'Bogomolov.geo_current_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_current_periodic

/-- info: 'Bogomolov.geoProb_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProb_probability

/-- info: 'Bogomolov.geoProb_ae_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProb_ae_iff

/-- info: 'Bogomolov.geoProb_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProb_ae

/-- info: 'Bogomolov.geoProb_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProb_mem

/-- info: 'Bogomolov.geoProb_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProb_integral

/-- info: 'Bogomolov.geoProb_section_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProb_section_exists

/-- info: 'Bogomolov.geoProb_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProb_stationary

/-- info: 'Bogomolov.geo_section_sq_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_section_sq_smooth

/-- info: 'Bogomolov.geo_section_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_section_nonzero

/-- info: 'Bogomolov.geo_section_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_section_zero

/-- info: 'Bogomolov.geoWeightedSection_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeightedSection_smooth

/-- info: 'Bogomolov.geoWeightedSection_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeightedSection_periodic

/-- info: 'Bogomolov.geoWeightedSection_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeightedSection_exp

/-- info: 'Bogomolov.MetricPeriodic.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPeriodic.const

/-- info: 'Bogomolov.MetricPeriodic.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPeriodic.add

/-- info: 'Bogomolov.MetricPeriodic.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPeriodic.mul

/-- info: 'Bogomolov.MetricPeriodic.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPeriodic.prod

/-- info: 'Bogomolov.MetricPeriodic.diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPeriodic.diff

/-- info: 'Bogomolov.MetricPeriodic.partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPeriodic.partial

/-- info: 'Bogomolov.metricPartial_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPartial_const

/-- info: 'Bogomolov.metricPartial_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPartial_add

/-- info: 'Bogomolov.metricPartial_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPartial_mul

/-- info: 'Bogomolov.metricPartial_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPartial_prod

/-- info: 'Bogomolov.metricPartial_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPartial_second

/-- info: 'Bogomolov.metricPartial_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPartial_comm

/-- info: 'Bogomolov.metric_integrable_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_integrable_bounded

/-- info: 'Bogomolov.MetricPeriodic.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPeriodic.integrable

/-- info: 'Bogomolov.MetricPeriodic.translate_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPeriodic.translate_integral

/-- info: 'Bogomolov.MetricPeriodic.fderiv_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPeriodic.fderiv_integral

/-- info: 'Bogomolov.MetricPeriodic.direction_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPeriodic.direction_integral

/-- info: 'Bogomolov.MetricPeriodic.partial_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPeriodic.partial_integral

/-- info: 'Bogomolov.geoPairFrame_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairFrame_value

/-- info: 'Bogomolov.geoAlternating_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAlternating_frame

/-- info: 'Bogomolov.geo_pair_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_pair_expansion

/-- info: 'Bogomolov.geoAlternating_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAlternating_expansion

/-- info: 'Bogomolov.geo_piola_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_piola_cancel

/-- info: 'Bogomolov.geo_piola_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_piola_algebra

/-- info: 'Bogomolov.geoRowMatrix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRowMatrix_bound

/-- info: 'Bogomolov.geoRowTest_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRowTest_bound

/-- info: 'Bogomolov.geoRowMatrix_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRowMatrix_measurable

/-- info: 'Bogomolov.geoRowTest_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRowTest_measurable

/-- info: 'Bogomolov.pairLinear_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairLinear_apply

/-- info: 'Bogomolov.pairLinear_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairLinear_injective

/-- info: 'Bogomolov.pairLinear_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairLinear_jacobian

/-- info: 'Bogomolov.geoSample_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSample_diagonal

/-- info: 'Bogomolov.geoSample_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSample_mem

/-- info: 'Bogomolov.geoSample_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSample_id

/-- info: 'Bogomolov.geoSample_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSample_plane

/-- info: 'Bogomolov.geoSample_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSample_projection

/-- info: 'Bogomolov.geoSample_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSample_complex

/-- info: 'Bogomolov.geoSecond_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSecond_linear

/-- info: 'Bogomolov.geoSecond_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSecond_exp

/-- info: 'Bogomolov.geoSecond_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSecond_add

/-- info: 'Bogomolov.geoSecond_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSecond_smul

/-- info: 'Bogomolov.geoSecond_exp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSecond_exp_lower

/-- info: 'Bogomolov.metricSign_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSign_swap

/-- info: 'Bogomolov.metric_signed_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_signed_cancel

/-- info: 'Bogomolov.metricCofactor_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCofactor_periodic

/-- info: 'Bogomolov.metric_cofactor_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_cofactor_divergence

/-- info: 'Bogomolov.metric_det_row_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_det_row_expansion

/-- info: 'Bogomolov.metric_det_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_det_divergence

/-- info: 'Bogomolov.geoShear_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoShear_apply

/-- info: 'Bogomolov.geoShear_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoShear_det

/-- info: 'Bogomolov.geoAlternating_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoAlternating_change

/-- info: 'Bogomolov.geoShear_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoShear_pair

/-- info: 'Bogomolov.geoShear_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoShear_frame

/-- info: 'Bogomolov.geoPiola_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPiola_smooth

/-- info: 'Bogomolov.geoPiola_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPiola_identity

/-- info: 'Bogomolov.geo_complex_det_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_complex_det_nonneg

/-- info: 'Bogomolov.geo_oriented_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_oriented_factor

/-- info: 'Bogomolov.geo_oriented_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_oriented_jacobian

/-- info: 'Bogomolov.geo_oriented_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_oriented_unique

/-- info: 'Bogomolov.pairSet_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_image

/-- info: 'Bogomolov.pairSet_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_injective

/-- info: 'Bogomolov.pairSet_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_smooth

/-- info: 'Bogomolov.pairSet_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_deriv

/-- info: 'Bogomolov.pairSet_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_measurable

/-- info: 'Bogomolov.pairSet_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_dim

/-- info: 'Bogomolov.geoProb_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoProb_generic

/-- info: 'Bogomolov.geoSample_plane_avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSample_plane_avoids

/-- info: 'Bogomolov.geoSample_mean_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSample_mean_positive

/-- info: 'Bogomolov.geoSample_mean_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSample_mean_kernel

/-- info: 'Bogomolov.geoSample_frequencies_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSample_frequencies_positive

/-- info: 'Bogomolov.geo_fderiv_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_fderiv_periodic

/-- info: 'Bogomolov.geoSecond_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSecond_bound

/-- info: 'Bogomolov.geo_potential_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_potential_smooth

/-- info: 'Bogomolov.geo_potential_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_potential_pair

/-- info: 'Bogomolov.geoWeightLog_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeightLog_second

/-- info: 'Bogomolov.metricPartialMatrix_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPartialMatrix_periodic

/-- info: 'Bogomolov.metricPartialMatrix_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPartialMatrix_closed

/-- info: 'Bogomolov.metricPartialMatrix_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPartialMatrix_insert

/-- info: 'Bogomolov.metricMatrixAt_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMatrixAt_continuous

/-- info: 'Bogomolov.metric_det_row_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_det_row_integrable

/-- info: 'Bogomolov.metric_det_row_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_det_row_integral

/-- info: 'Bogomolov.metric_det_partial_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_det_partial_integral

/-- info: 'Bogomolov.metric_det_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_det_integral

/-- info: 'Bogomolov.geo_window_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_window_partial

/-- info: 'Bogomolov.geo_row_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_row_window

/-- info: 'Bogomolov.GeoLiftPatch.complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoLiftPatch.complex

/-- info: 'Bogomolov.GeoLiftPatch.cover_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoLiftPatch.cover_local

/-- info: 'Bogomolov.GeoLiftPatch.compact_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoLiftPatch.compact_near

/-- info: 'Bogomolov.pairDiagonal_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairDiagonal_apply

/-- info: 'Bogomolov.pairLinear_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairLinear_range

/-- info: 'Bogomolov.pairDiagonal_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairDiagonal_projection

/-- info: 'Bogomolov.blockFrame_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blockFrame_orthonormal

/-- info: 'Bogomolov.blockFrame_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blockFrame_measurable

/-- info: 'Bogomolov.blockFrame_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.blockFrame_span

/-- info: 'Bogomolov.pairSet_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_lintegral

/-- info: 'Bogomolov.pairSet_immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_immersion

/-- info: 'Bogomolov.pairSet_aemeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_aemeasurable

/-- info: 'Bogomolov.pairSet_chart_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_chart_integral

/-- info: 'Bogomolov.geoSampleAt_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSampleAt_periods

/-- info: 'Bogomolov.geoSampleAt_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSampleAt_cell

/-- info: 'Bogomolov.geoSampleAt_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSampleAt_probability

/-- info: 'Bogomolov.geoSampleAt_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSampleAt_id

/-- info: 'Bogomolov.geoSampleAt_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSampleAt_plane

/-- info: 'Bogomolov.geoSampleAt_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSampleAt_complex

/-- info: 'Bogomolov.geoSampleAt_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSampleAt_mean

/-- info: 'Bogomolov.geoSampleAt_mean_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSampleAt_mean_kernel

/-- info: 'Bogomolov.geoSampleAt_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSampleAt_diagonal

/-- info: 'Bogomolov.leviRow_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviRow_periodic

/-- info: 'Bogomolov.leviRow_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviRow_derivative

/-- info: 'Bogomolov.leviRow_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviRow_partial

/-- info: 'Bogomolov.leviMatrix_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviMatrix_integral

/-- info: 'Bogomolov.geo_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_orientation

/-- info: 'Bogomolov.GeoOrientation.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.square

/-- info: 'Bogomolov.GeoOrientation.frame_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.frame_measurable

/-- info: 'Bogomolov.GeoOrientation.jac_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.jac_measurable

/-- info: 'Bogomolov.GeoOrientation.jac_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.jac_bound

/-- info: 'Bogomolov.GeoOrientation.periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.periodic

/-- info: 'Bogomolov.GeoOrientation.current_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.current_periodic

/-- info: 'Bogomolov.pairSet_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_ae

/-- info: 'Bogomolov.product_image_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.product_image_weight

/-- info: 'Bogomolov.GeoExtension.subvar_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.subvar_mono

/-- info: 'Bogomolov.GeoExtension.archMass_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archMass_univ

/-- info: 'Bogomolov.GeoExtension.archMass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archMass_pos

/-- info: 'Bogomolov.GeoExtension.archMass_univ_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archMass_univ_pos

/-- info: 'Bogomolov.GeoExtension.archSample_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archSample_periods

/-- info: 'Bogomolov.GeoExtension.archSample_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archSample_prob

/-- info: 'Bogomolov.GeoExtension.archSample_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archSample_complex

/-- info: 'Bogomolov.GeoExtension.archSample_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archSample_kernel

/-- info: 'Bogomolov.GeoExtension.archSample_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archSample_dimension

/-- info: 'Bogomolov.GeoExtension.archSample_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archSample_diagonal

/-- info: 'Bogomolov.GeoExtension.archSample_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.archSample_positive

/-- info: 'Bogomolov.metric_inner_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_inner_derivative

/-- info: 'Bogomolov.metric_inner_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_inner_partial

/-- info: 'Bogomolov.metric_norm_log_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_norm_log_derivative

/-- info: 'Bogomolov.metricPartial_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPartial_leibniz

/-- info: 'Bogomolov.metricPartial_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPartial_congr

/-- info: 'Bogomolov.metric_norm_log_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_norm_log_row

/-- info: 'Bogomolov.metric_norm_log_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_norm_log_clear

/-- info: 'Bogomolov.GeoLiftPatch.measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoLiftPatch.measure

/-- info: 'Bogomolov.GeoLiftPatch.ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoLiftPatch.ae

/-- info: 'Bogomolov.GeoLiftPatch.oriented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoLiftPatch.oriented

/-- info: 'Bogomolov.GeoLiftPatch.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoLiftPatch.integral

/-- info: 'Bogomolov.geoWeightedSection_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeightedSection_pair

/-- info: 'Bogomolov.geoWeightedSection_lap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeightedSection_lap

/-- info: 'Bogomolov.pairProjection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairProjection_apply

/-- info: 'Bogomolov.pairProjection_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairProjection_continuous

/-- info: 'Bogomolov.pairProjection_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairProjection_star

/-- info: 'Bogomolov.pairProjection_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairProjection_integrable

/-- info: 'Bogomolov.mean_as_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.mean_as_integral

/-- info: 'Bogomolov.pairWeight_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairWeight_measurable

/-- info: 'Bogomolov.pairPatch_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairPatch_frame

/-- info: 'Bogomolov.pairPatch_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairPatch_image

/-- info: 'Bogomolov.metricDissection_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDissection_range

/-- info: 'Bogomolov.metricDissection_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDissection_image

/-- info: 'Bogomolov.fs_potential_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fs_potential_smooth

/-- info: 'Bogomolov.metric_levi_fs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_levi_fs

/-- info: 'Bogomolov.fsHermitian_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsHermitian_scale

/-- info: 'Bogomolov.fsHermitian_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsHermitian_vertical

/-- info: 'Bogomolov.fsHermitian_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsHermitian_conj

/-- info: 'Bogomolov.GeoOrientation.window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.window

/-- info: 'Bogomolov.GeoOrientation.local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.local

/-- info: 'Bogomolov.GeoOrientation.stokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.stokes

/-- info: 'Bogomolov.GeoOrientation.period_stokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.period_stokes

/-- info: 'Bogomolov.geo_weighted_section_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_weighted_section_mean

/-- info: 'Bogomolov.geo_weighted_curve_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_weighted_curve_mean

/-- info: 'Bogomolov.pairForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairForm_apply

/-- info: 'Bogomolov.pairForm_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairForm_integral

/-- info: 'Bogomolov.pairSet_integral_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_integral_union

/-- info: 'Bogomolov.pairSet_double_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_double_union

/-- info: 'Bogomolov.metricCycleImage_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCycleImage_regular

/-- info: 'Bogomolov.metricCycleImage_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCycleImage_lintegral

/-- info: 'Bogomolov.metricCycleImage_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCycleImage_real

/-- info: 'Bogomolov.leviPair_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviPair_change

/-- info: 'Bogomolov.hermitianLevi_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermitianLevi_change

/-- info: 'Bogomolov.leviPair_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.leviPair_linear

/-- info: 'Bogomolov.hermitianLevi_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermitianLevi_linear

/-- info: 'Bogomolov.geoRowsMap_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRowsMap_integer

/-- info: 'Bogomolov.GeoOrientation.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.integrable

/-- info: 'Bogomolov.GeoOrientation.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.derivative

/-- info: 'Bogomolov.GeoOrientation.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.average

/-- info: 'Bogomolov.geoPrimitive_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPrimitive_layer

/-- info: 'Bogomolov.geoPrimitive_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPrimitive_moment

/-- info: 'Bogomolov.pairProjection_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairProjection_trace

/-- info: 'Bogomolov.pairProjection_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairProjection_cross

/-- info: 'Bogomolov.pairForm_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairForm_frame

/-- info: 'Bogomolov.pairDissection_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairDissection_image

/-- info: 'Bogomolov.metricChange_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChange_domain

/-- info: 'Bogomolov.metricChange_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChange_cell

/-- info: 'Bogomolov.metricChange_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChange_mass

/-- info: 'Bogomolov.metricChange_sample_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChange_sample_mass

/-- info: 'Bogomolov.metricSystemVector_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSystemVector_ne

/-- info: 'Bogomolov.metricSystemVector_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSystemVector_analytic

/-- info: 'Bogomolov.fsDifference_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsDifference_periodic

/-- info: 'Bogomolov.metricSystemVector_frame_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSystemVector_frame_ne

/-- info: 'Bogomolov.fsDifference_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsDifference_frame

/-- info: 'Bogomolov.fsDifference_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsDifference_smooth

/-- info: 'Bogomolov.systemCurvature_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.systemCurvature_frame

/-- info: 'Bogomolov.GeoLiftPatch.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoLiftPatch.integrable

/-- info: 'Bogomolov.GeoOrientation.patch_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.patch_push

/-- info: 'Bogomolov.GeoOrientation.cycle_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.cycle_push

/-- info: 'Bogomolov.geo_projection_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_chart

/-- info: 'Bogomolov.geo_projection_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_projection_ball

/-- info: 'Bogomolov.geoCycle_outer_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCycle_outer_ball

/-- info: 'Bogomolov.metricChange_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChange_volume

/-- info: 'Bogomolov.metricChange_gram_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChange_gram_det

/-- info: 'Bogomolov.metricChange_determinant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChange_determinant

/-- info: 'Bogomolov.fsPullback_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsPullback_periodic

/-- info: 'Bogomolov.fsPullback_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsPullback_smooth

/-- info: 'Bogomolov.fsMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsMatrix_eq

/-- info: 'Bogomolov.fsMatrix_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsMatrix_integral

/-- info: 'Bogomolov.fsMatrix_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsMatrix_continuous

/-- info: 'Bogomolov.fsMatrix_det_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsMatrix_det_integrable

/-- info: 'Bogomolov.geo_fixed_translates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_fixed_translates

/-- info: 'Bogomolov.GeoOrientation.integral_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.integral_period

/-- info: 'Bogomolov.geoWeight_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeight_integral

/-- info: 'Bogomolov.geoWeight_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeight_integrable

/-- info: 'Bogomolov.geoWeight_locally_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeight_locally_finite

/-- info: 'Bogomolov.geoDifference_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDifference_finite

/-- info: 'Bogomolov.geoDifference_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoDifference_average

/-- info: 'Bogomolov.fsChartPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChartPoint_eq

/-- info: 'Bogomolov.fsChartPoint_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChartPoint_ne

/-- info: 'Bogomolov.fsChartPoint_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChartPoint_norm

/-- info: 'Bogomolov.fsChartPoint_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChartPoint_self

/-- info: 'Bogomolov.fsChartPoint_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChartPoint_linear

/-- info: 'Bogomolov.fsChartLinear_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChartLinear_pair

/-- info: 'Bogomolov.fsPair_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsPair_chart

/-- info: 'Bogomolov.fsChartPoint_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChartPoint_analytic

/-- info: 'Bogomolov.fsChartPoint_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChartPoint_deriv

/-- info: 'Bogomolov.fsChart_log_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChart_log_smooth

/-- info: 'Bogomolov.fsChart_log_levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChart_log_levi

/-- info: 'Bogomolov.geo_coord_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_coord_integral

/-- info: 'Bogomolov.geoMovedRows_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoMovedRows_integral

/-- info: 'Bogomolov.GeoOrientation.alternating_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.alternating_period

/-- info: 'Bogomolov.geo_riesz_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_riesz_point

/-- info: 'Bogomolov.Stationary.riesz_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.riesz_rate

/-- info: 'Bogomolov.geoCenterMass_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCenterMass_deriv

/-- info: 'Bogomolov.fsSystemChart_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsSystemChart_analytic

/-- info: 'Bogomolov.fsDifference_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsDifference_chart

/-- info: 'Bogomolov.metricPotential_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPotential_hermitian

/-- info: 'Bogomolov.systemCurvature_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.systemCurvature_chart

/-- info: 'Bogomolov.geoPeriodMass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPeriodMass_pos

/-- info: 'Bogomolov.GeoOrientation.shear_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.shear_integral

/-- info: 'Bogomolov.GeoOrientation.periodMass_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.periodMass_integer

/-- info: 'Bogomolov.geoPrimitive_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPrimitive_average

/-- info: 'Bogomolov.geoPrimitive_bound_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPrimitive_bound_mass

/-- info: 'Bogomolov.Stationary.riesz_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.riesz_deriv

/-- info: 'Bogomolov.metric_hermPair_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_hermPair_basis

/-- info: 'Bogomolov.fsAffinePotential_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffinePotential_periodic

/-- info: 'Bogomolov.fsAffineChart_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffineChart_analytic

/-- info: 'Bogomolov.fsAffineChart_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffineChart_column

/-- info: 'Bogomolov.fsAffinePotential_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffinePotential_smooth

/-- info: 'Bogomolov.fsAffineMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffineMatrix_eq

/-- info: 'Bogomolov.fsAffineDensity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffineDensity_eq

/-- info: 'Bogomolov.fsAffineDensity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffineDensity_nonneg

/-- info: 'Bogomolov.fsAffineMatrix_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffineMatrix_continuous

/-- info: 'Bogomolov.fsAffineDensity_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffineDensity_continuous

/-- info: 'Bogomolov.fsAffineMatrix_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffineMatrix_integral

/-- info: 'Bogomolov.fsAffineDensity_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffineDensity_integral

/-- info: 'Bogomolov.fsAffineDensity_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsAffineDensity_lintegral

/-- info: 'Bogomolov.GeoOrientation.mean_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoOrientation.mean_periods

/-- info: 'Bogomolov.geoSample_mean_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSample_mean_periods

/-- info: 'Bogomolov.geo_log_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_log_growth

/-- info: 'Bogomolov.geoCenterMass_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCenterMass_upper

/-- info: 'Bogomolov.geoCenterMass_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCenterMass_lower

/-- info: 'Bogomolov.metric_gaussian_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_gaussian_mass

/-- info: 'Bogomolov.metric_gaussian_preserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_gaussian_preserving

/-- info: 'Bogomolov.metricEuclideanProjection_preserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEuclideanProjection_preserving

/-- info: 'Bogomolov.metric_hermPair_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_hermPair_pi

/-- info: 'Bogomolov.metric_pi_axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_pi_axes

/-- info: 'Bogomolov.metric_bad_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_bad_null

/-- info: 'Bogomolov.metric_pi_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_pi_measure

/-- info: 'Bogomolov.metric_pi_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_pi_cell

/-- info: 'Bogomolov.metric_pi_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_pi_normalization

/-- info: 'Bogomolov.geo_growth_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_growth_limit

/-- info: 'Bogomolov.Stationary.pole_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.pole_bound

/-- info: 'Bogomolov.fsChartCell_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChartCell_measurable

/-- info: 'Bogomolov.fsChartCell_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsChartCell_full

/-- info: 'Bogomolov.metric_crofton_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_crofton_system

/-- info: 'Bogomolov.metric_crofton_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_crofton_coordinate

/-- info: 'Bogomolov.geoWeight_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeight_finite

/-- info: 'Bogomolov.geoWeight_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeight_real

/-- info: 'Bogomolov.geoWeight_compact_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeight_compact_le

/-- info: 'Bogomolov.geo_test_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_test_near

/-- info: 'Bogomolov.geoWeight_outer_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoWeight_outer_ball

/-- info: 'Bogomolov.metricReindex_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricReindex_rename

/-- info: 'Bogomolov.metricReindex_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricReindex_topology

/-- info: 'Bogomolov.metricReindex_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricReindex_closed

/-- info: 'Bogomolov.metricReindex_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricReindex_nonzero

/-- info: 'Bogomolov.metricReindex_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricReindex_separates

/-- info: 'Bogomolov.metricReindex_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricReindex_range

/-- info: 'Bogomolov.metric_hilbert_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_hilbert_restriction

/-- info: 'Bogomolov.metricReindex_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricReindex_hilbert

/-- info: 'Bogomolov.metricReindex_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricReindex_dimension

/-- info: 'Bogomolov.metricReindex_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricReindex_degree

/-- info: 'Bogomolov.metric_coordinate_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_coordinate_order

/-- info: 'Bogomolov.geo_cycle_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cycle_pole

/-- info: 'Bogomolov.metric_geoCell_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_geoCell_inj

/-- info: 'Bogomolov.metric_geoCell_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_geoCell_rep

/-- info: 'Bogomolov.metricSingleCell_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSingleCell_disjoint

/-- info: 'Bogomolov.metricSingleCell_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSingleCell_union

/-- info: 'Bogomolov.metricSingleCell_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSingleCell_area

/-- info: 'Bogomolov.metric_degree_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_degree_chart

/-- info: 'Bogomolov.geo_period_cut_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_period_cut_integral

/-- info: 'Bogomolov.geo_period_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_period_pole

/-- info: 'Bogomolov.metricGraphForms_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGraphForms_eval

/-- info: 'Bogomolov.metricGraph_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGraph_ne

/-- info: 'Bogomolov.metricGraph_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGraph_separates

/-- info: 'Bogomolov.metricGraphForms_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGraphForms_degree

/-- info: 'Bogomolov.metricGraph_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGraph_topology

/-- info: 'Bogomolov.metricGraph_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGraph_closed

/-- info: 'Bogomolov.metric_restrict_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_restrict_ideal

/-- info: 'Bogomolov.metricGraph_saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGraph_saturated

/-- info: 'Bogomolov.metricGraph_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGraph_degree

/-- info: 'Bogomolov.geo_periodic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_periodic_bound

/-- info: 'Bogomolov.geo_periodic_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_periodic_quadratic

/-- info: 'Bogomolov.metric_energy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_energy_pos

/-- info: 'Bogomolov.metric_euclidean_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_euclidean_scale

/-- info: 'Bogomolov.metric_euclidean_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_euclidean_box

/-- info: 'Bogomolov.metricTensor_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTensor_degree

/-- info: 'Bogomolov.metricTensor_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTensor_ne

/-- info: 'Bogomolov.metricTensor_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTensor_log

/-- info: 'Bogomolov.fsDifference_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsDifference_formula

/-- info: 'Bogomolov.fsDifference_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsDifference_coordinate

/-- info: 'Bogomolov.fsDifference_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsDifference_graph

/-- info: 'Bogomolov.fsDifference_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fsDifference_tensor

/-- info: 'Bogomolov.metricSeries_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSeries_chart

/-- info: 'Bogomolov.metricSeries_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSeries_closed

/-- info: 'Bogomolov.metricSeries_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSeries_inverse

/-- info: 'Bogomolov.metricSeries_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSeries_topology

/-- info: 'Bogomolov.metricSeries_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSeries_scaled

/-- info: 'Bogomolov.metricSeries_scaled_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSeries_scaled_dimension

/-- info: 'Bogomolov.geoSmoothing_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSmoothing_tendsto

/-- info: 'Bogomolov.geoSmoothing_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSmoothing_bounds

/-- info: 'Bogomolov.geoSmoothing_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSmoothing_pole

/-- info: 'Bogomolov.geoSmoothing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSmoothing_le

/-- info: 'Bogomolov.geoSmoothing_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSmoothing_smooth

/-- info: 'Bogomolov.geoSmoothing_sublinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSmoothing_sublinear

/-- info: 'Bogomolov.shiftPairForms_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftPairForms_degree

/-- info: 'Bogomolov.shiftPairForms_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftPairForms_value

/-- info: 'Bogomolov.shiftPairForms_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftPairForms_ne

/-- info: 'Bogomolov.basePotential_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.basePotential_smooth

/-- info: 'Bogomolov.shiftPair_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftPair_potential

/-- info: 'Bogomolov.shiftTensor_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftTensor_degree

/-- info: 'Bogomolov.shiftSystem_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftSystem_degree

/-- info: 'Bogomolov.shiftTensor_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftTensor_ne

/-- info: 'Bogomolov.shiftSystem_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftSystem_value

/-- info: 'Bogomolov.shiftSystem_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftSystem_ne

/-- info: 'Bogomolov.shiftSystem_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftSystem_geometric

/-- info: 'Bogomolov.shiftSystem_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftSystem_potential

/-- info: 'Bogomolov.metricTensorPoint_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTensorPoint_nonzero

/-- info: 'Bogomolov.metricTensorPoint_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTensorPoint_smul

/-- info: 'Bogomolov.metricTensorPoint_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTensorPoint_map

/-- info: 'Bogomolov.metricTensorPoint_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTensorPoint_norm

/-- info: 'Bogomolov.metricTensorPoint_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTensorPoint_log

/-- info: 'Bogomolov.metricTensorPoint_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTensorPoint_forms

/-- info: 'Bogomolov.metricFamily_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_nonzero

/-- info: 'Bogomolov.metricVeronese_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricVeronese_forms

/-- info: 'Bogomolov.metricVPair_segre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricVPair_segre

/-- info: 'Bogomolov.metricVeronese_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricVeronese_eval

/-- info: 'Bogomolov.geoSecond_const_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSecond_const_add

/-- info: 'Bogomolov.geoSecond_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSecond_add_const

/-- info: 'Bogomolov.geoLogNorm_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLogNorm_second

/-- info: 'Bogomolov.geoSmoothing_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSmoothing_second

/-- info: 'Bogomolov.geoGradient_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoGradient_at

/-- info: 'Bogomolov.geoSmoothing_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSmoothing_trace

/-- info: 'Bogomolov.shiftConvolution_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftConvolution_sum

/-- info: 'Bogomolov.ShiftConstant.left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ShiftConstant.left

/-- info: 'Bogomolov.ShiftConstant.right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ShiftConstant.right

/-- info: 'Bogomolov.Trig.shift_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.shift_constant

/-- info: 'Bogomolov.common_shift_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.common_shift_constant

/-- info: 'Bogomolov.metricTensorSeries_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTensorSeries_prod

/-- info: 'Bogomolov.metricFamily_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_regular

/-- info: 'Bogomolov.metricFamily_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_algebraic

/-- info: 'Bogomolov.metricFamily_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_row

/-- info: 'Bogomolov.metricFamily_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_inverse

/-- info: 'Bogomolov.metricFamily_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_closed

/-- info: 'Bogomolov.metricFamily_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_topology

/-- info: 'Bogomolov.metricEndPair_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPair_injective

/-- info: 'Bogomolov.metricEndPower_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPower_closed

/-- info: 'Bogomolov.metricEndPower_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPower_dimension

/-- info: 'Bogomolov.metricEndPower_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPower_proper

/-- info: 'Bogomolov.geo_gradient_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_gradient_periodic

/-- info: 'Bogomolov.geo_green_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_green_trace

/-- info: 'Bogomolov.geoLap_const_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLap_const_add

/-- info: 'Bogomolov.geoLap_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLap_periodic

/-- info: 'Bogomolov.geoTangentialDiv_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoTangentialDiv_local

/-- info: 'Bogomolov.geoLap_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLap_local

/-- info: 'Bogomolov.geoCell_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCell_integrable

/-- info: 'Bogomolov.geo_green_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_green_identity

/-- info: 'Bogomolov.ShiftConstant.oscillation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ShiftConstant.oscillation

/-- info: 'Bogomolov.metric_zero_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_zero_oscillation

/-- info: 'Bogomolov.metric_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_sum_zero

/-- info: 'Bogomolov.metric_common_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_common_average

/-- info: 'Bogomolov.metricFamily_segre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_segre

/-- info: 'Bogomolov.metricFamily_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_separates

/-- info: 'Bogomolov.metricFamily_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_dimension

/-- info: 'Bogomolov.metric_mixed_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_mixed_derivative

/-- info: 'Bogomolov.metric_sparse_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_sparse_derivative

/-- info: 'Bogomolov.metricEnd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEnd_polynomial

/-- info: 'Bogomolov.metricEnd_firstDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEnd_firstDegree

/-- info: 'Bogomolov.metricProduct_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricProduct_green

/-- info: 'Bogomolov.metricPower_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPower_green

/-- info: 'Bogomolov.metricEndPower_rigidGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPower_rigidGreen

/-- info: 'Bogomolov.metricEndPower_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPower_green

/-- info: 'Bogomolov.series_hilbert_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.series_hilbert_eq

/-- info: 'Bogomolov.orbitPair_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.orbitPair_nonzero

/-- info: 'Bogomolov.KummerPresentation.regular_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.regular_multiple

/-- info: 'Bogomolov.KummerPresentation.orbitPair_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.orbitPair_closed

/-- info: 'Bogomolov.KummerPresentation.orbitPair_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.orbitPair_topology

/-- info: 'Bogomolov.KummerPresentation.orbitPair_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.orbitPair_regular

/-- info: 'Bogomolov.KummerPresentation.orbitPair_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.orbitPair_inverse

/-- info: 'Bogomolov.KummerPresentation.orbitPair_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.orbitPair_degree

/-- info: 'Bogomolov.KummerPresentation.orbitPair_endo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.KummerPresentation.orbitPair_endo

/-- info: 'Bogomolov.geo_plelong_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_plelong_regular

/-- info: 'Bogomolov.metric_periodic_family_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_periodic_family_bound

/-- info: 'Bogomolov.metric_average_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_average_complex

/-- info: 'Bogomolov.metric_average_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_average_padded

/-- info: 'Bogomolov.metricFamily_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_step

/-- info: 'Bogomolov.metricFamily_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_iterate

/-- info: 'Bogomolov.metricFamily_rigidGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_rigidGreen

/-- info: 'Bogomolov.metricFamily_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_green

/-- info: 'Bogomolov.GeoExtension.metricEndPower_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.metricEndPower_embed

/-- info: 'Bogomolov.GeoExtension.metricEndPower_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.metricEndPower_hilbert

/-- info: 'Bogomolov.GeoExtension.metricEndPower_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.metricEndPower_degree

/-- info: 'Bogomolov.GeoExtension.metricEndPower_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.metricEndPower_mixed

/-- info: 'Bogomolov.GeoExtension.metricEndPower_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.metricEndPower_first

/-- info: 'Bogomolov.metricSeries_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSeries_analytic

/-- info: 'Bogomolov.metricEndPower_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPower_equiv

/-- info: 'Bogomolov.metricEndFrame_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndFrame_analytic

/-- info: 'Bogomolov.metricEndFrame_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndFrame_scale

/-- info: 'Bogomolov.metricEndFrame_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndFrame_spec

/-- info: 'Bogomolov.orbitPair_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.orbitPair_comp

/-- info: 'Bogomolov.orbitPair_scaledSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.orbitPair_scaledSeries

/-- info: 'Bogomolov.power_pair_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.power_pair_degree

/-- info: 'Bogomolov.orbitPair_degreePolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.orbitPair_degreePolynomial

/-- info: 'Bogomolov.orbitPair_firstDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.orbitPair_firstDegree

/-- info: 'Bogomolov.geoSmoothing_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoSmoothing_integral

/-- info: 'Bogomolov.geo_plelong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_plelong

/-- info: 'Bogomolov.hermitianLevi_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermitianLevi_add

/-- info: 'Bogomolov.hermitianLevi_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermitianLevi_const

/-- info: 'Bogomolov.hermitianLevi_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermitianLevi_shift

/-- info: 'Bogomolov.hermitianLevi_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.hermitianLevi_sum

/-- info: 'Bogomolov.pairedLevi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairedLevi

/-- info: 'Bogomolov.shiftSystem_levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.shiftSystem_levi

/-- info: 'Bogomolov.metricLevi_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLevi_affine

/-- info: 'Bogomolov.metricEndFrame_Levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndFrame_Levi

/-- info: 'Bogomolov.metricEndPower_Levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPower_Levi

/-- info: 'Bogomolov.PolarizedModel.orbitFamily_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbitFamily_eq

/-- info: 'Bogomolov.PolarizedModel.orbitFamily_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbitFamily_regular

/-- info: 'Bogomolov.PolarizedModel.orbitFamily_recovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbitFamily_recovers

/-- info: 'Bogomolov.PolarizedModel.orbitEnd_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbitEnd_regular

/-- info: 'Bogomolov.PolarizedModel.orbitEnd_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbitEnd_trace

/-- info: 'Bogomolov.PolarizedModel.uniform_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.uniform_parallelogram

/-- info: 'Bogomolov.PolarizedModel.orbit_height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbit_height_le

/-- info: 'Bogomolov.geoPrimitive_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPrimitive_outer

/-- info: 'Bogomolov.Stationary.riesz_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.riesz_decay

/-- info: 'Bogomolov.metric_periodic_levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_periodic_levi

/-- info: 'Bogomolov.metric_levi_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_levi_mean_zero

/-- info: 'Bogomolov.metric_levi_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_levi_approximation

/-- info: 'Bogomolov.metricHessian_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHessian_comp

/-- info: 'Bogomolov.metricHessian_holomorphic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHessian_holomorphic

/-- info: 'Bogomolov.metricLevi_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLevi_disc

/-- info: 'Bogomolov.metricHessian_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHessian_linear

/-- info: 'Bogomolov.metricLevi_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLevi_sum

/-- info: 'Bogomolov.metricFamilyFrame_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamilyFrame_analytic

/-- info: 'Bogomolov.metricFamilyFrame_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamilyFrame_scale

/-- info: 'Bogomolov.metricFamily_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_equiv

/-- info: 'Bogomolov.metricFamilyFrame_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamilyFrame_spec

/-- info: 'Bogomolov.metricFamilyFrame_levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamilyFrame_levi

/-- info: 'Bogomolov.metricFamily_levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_levi

/-- info: 'Bogomolov.metricEndPower_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPower_coordinates

/-- info: 'Bogomolov.metricEndPower_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPower_volume

/-- info: 'Bogomolov.squareForward_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareForward_spec

/-- info: 'Bogomolov.squareBackward_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareBackward_spec

/-- info: 'Bogomolov.squareUniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareUniform

/-- info: 'Bogomolov.ProjectiveFlag.orbit_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.orbit_integral

/-- info: 'Bogomolov.ProjectiveFlag.orbit_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.orbit_start

/-- info: 'Bogomolov.ProjectiveFlag.orbit_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.orbit_degree

/-- info: 'Bogomolov.ProjectiveFlag.orbit_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.orbit_first

/-- info: 'Bogomolov.ProjectiveFlag.orbit_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.orbit_ratio

/-- info: 'Bogomolov.PolarizedModel.orbitWeight_recovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbitWeight_recovers

/-- info: 'Bogomolov.PolarizedModel.orbitWeight_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbitWeight_regular

/-- info: 'Bogomolov.PolarizedModel.orbitWeight_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbitWeight_trace

/-- info: 'Bogomolov.PolarizedModel.orbitWeight_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbitWeight_height

/-- info: 'Bogomolov.PolarizedModel.orbitWeight_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbitWeight_dense

/-- info: 'Bogomolov.geo_inverse_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_inverse_decay

/-- info: 'Bogomolov.geoCenterMass_full_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCenterMass_full_lower

/-- info: 'Bogomolov.systemCurvature_sesq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.systemCurvature_sesq

/-- info: 'Bogomolov.metricCompression_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCompression_inner

/-- info: 'Bogomolov.metricSesq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSesq_sum

/-- info: 'Bogomolov.metricCompression_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCompression_factor

/-- info: 'Bogomolov.metricCompression_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCompression_det

/-- info: 'Bogomolov.metric_complex_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_complex_factor

/-- info: 'Bogomolov.metricCompression_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCompression_orthonormal

/-- info: 'Bogomolov.metric_hermitian_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_hermitian_line

/-- info: 'Bogomolov.metricCurve_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCurve_disc

/-- info: 'Bogomolov.metricFamily_dimension_of_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_dimension_of_integral

/-- info: 'Bogomolov.metricFamilyGram_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamilyGram_inner

/-- info: 'Bogomolov.metricFamilyOperator_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamilyOperator_inner

/-- info: 'Bogomolov.metricFamily_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_coordinates

/-- info: 'Bogomolov.metricUniform_mass_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricUniform_mass_equal

/-- info: 'Bogomolov.metricPlaneFactor_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPlaneFactor_power

/-- info: 'Bogomolov.metricEndPower_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPower_ambient

/-- info: 'Bogomolov.metricEndPower_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricEndPower_sample

/-- info: 'Bogomolov.squareLevi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareLevi

/-- info: 'Bogomolov.squareAxes_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareAxes_inner

/-- info: 'Bogomolov.SectionFamily.signed_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.signed_pair

/-- info: 'Bogomolov.signed_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signed_comparison

/-- info: 'Bogomolov.Stationary.riesz_absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Stationary.riesz_absorb

/-- info: 'Bogomolov.metric_det_continuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_det_continuity

/-- info: 'Bogomolov.metricSesq_unit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSesq_unit_bound

/-- info: 'Bogomolov.metricCompression_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCompression_bound

/-- info: 'Bogomolov.metricCompression_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCompression_scaled

/-- info: 'Bogomolov.metricDisk_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDisk_inj

/-- info: 'Bogomolov.metricDisk_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDisk_area

/-- info: 'Bogomolov.metricDisk_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDisk_trace

/-- info: 'Bogomolov.metricDisk_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDisk_tangent

/-- info: 'Bogomolov.metricDisk_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDisk_plane

/-- info: 'Bogomolov.metricDisk_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDisk_test

/-- info: 'Bogomolov.MetricRows.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricRows.regular

/-- info: 'Bogomolov.MetricRows.separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricRows.separates

/-- info: 'Bogomolov.MetricRows.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricRows.closed

/-- info: 'Bogomolov.MetricRows.topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricRows.topology

/-- info: 'Bogomolov.MetricRows.dimension_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricRows.dimension_eq

/-- info: 'Bogomolov.metricGramPencil_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramPencil_zero

/-- info: 'Bogomolov.metricGramPencil_deriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramPencil_deriv_zero

/-- info: 'Bogomolov.metricGramPencil_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramPencil_deriv

/-- info: 'Bogomolov.metricGramRate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramRate_zero

/-- info: 'Bogomolov.metricGramMatrix_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramMatrix_continuous

/-- info: 'Bogomolov.metricGramPencil_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramPencil_continuous

/-- info: 'Bogomolov.metricGramRate_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramRate_continuous

/-- info: 'Bogomolov.metricGramRate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramRate_bound

/-- info: 'Bogomolov.metricGramPencil_integral_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramPencil_integral_deriv

/-- info: 'Bogomolov.canonicalLevi_adjust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonicalLevi_adjust

/-- info: 'Bogomolov.squareAxes_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareAxes_metric

/-- info: 'Bogomolov.PolarizedModel.signedRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.signedRegular

/-- info: 'Bogomolov.PolarizedModel.orbitPair_signedRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PolarizedModel.orbitPair_signedRegular

/-- info: 'Bogomolov.family_split_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.family_split_eq

/-- info: 'Bogomolov.SectionFamily.RegularOn.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.RegularOn.split

/-- info: 'Bogomolov.SectionFamily.RegularOn.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.RegularOn.signed

/-- info: 'Bogomolov.signedFamily_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signedFamily_regular

/-- info: 'Bogomolov.splitFamily_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.splitFamily_regular

/-- info: 'Bogomolov.signedFamily_recovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signedFamily_recovers

/-- info: 'Bogomolov.splitFamily_recovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.splitFamily_recovers

/-- info: 'Bogomolov.reverseFamily_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.reverseFamily_regular

/-- info: 'Bogomolov.SectionFamily.Recovers.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.Recovers.split

/-- info: 'Bogomolov.geo_period_compact_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_period_compact_bound

/-- info: 'Bogomolov.metricParamLift_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricParamLift_basis

/-- info: 'Bogomolov.metricParamLift_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricParamLift_inverse

/-- info: 'Bogomolov.metricParamChart_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricParamChart_analytic

/-- info: 'Bogomolov.metricParamChart_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricParamChart_column

/-- info: 'Bogomolov.metricParamChart_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricParamChart_gram

/-- info: 'Bogomolov.metricChartIneq_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartIneq_exists

/-- info: 'Bogomolov.metricDiskPotential_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiskPotential_smooth

/-- info: 'Bogomolov.metricDiskPotential_levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiskPotential_levi

/-- info: 'Bogomolov.metricDiskPotential_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDiskPotential_frame

/-- info: 'Bogomolov.metricJoint_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_nonzero

/-- info: 'Bogomolov.metricJoint_segre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_segre

/-- info: 'Bogomolov.metricJoint_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_regular

/-- info: 'Bogomolov.metricJoint_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_rows

/-- info: 'Bogomolov.metricJoint_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_map

/-- info: 'Bogomolov.metricGramMatrix_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramMatrix_trace

/-- info: 'Bogomolov.metricGramPencil_ambient_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramPencil_ambient_deriv

/-- info: 'Bogomolov.metricGramMatrix_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramMatrix_integral

/-- info: 'Bogomolov.metricGramPencil_sample_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGramPencil_sample_deriv

/-- info: 'Bogomolov.SectionFamily.RegularOn.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.RegularOn.compose

/-- info: 'Bogomolov.SectionFamily.Recovers.compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SectionFamily.Recovers.compose

/-- info: 'Bogomolov.signedBase_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signedBase_ne

/-- info: 'Bogomolov.signedBase_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signedBase_family

/-- info: 'Bogomolov.signedBase_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signedBase_closed

/-- info: 'Bogomolov.signedBase_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signedBase_regular

/-- info: 'Bogomolov.signedBase_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signedBase_inverse

/-- info: 'Bogomolov.geo_cycle_absorb_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cycle_absorb_bound

/-- info: 'Bogomolov.metricPiece_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPiece_measurable

/-- info: 'Bogomolov.metricPiece_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPiece_image

/-- info: 'Bogomolov.metricCyclePoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCyclePoint_mem

/-- info: 'Bogomolov.metricCyclePoint_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCyclePoint_unique

/-- info: 'Bogomolov.metricCyclePoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCyclePoint_injective

/-- info: 'Bogomolov.metricCyclePoint_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCyclePoint_disjoint

/-- info: 'Bogomolov.metricCyclePoint_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCyclePoint_cover

/-- info: 'Bogomolov.metricCycleChart_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCycleChart_coords

/-- info: 'Bogomolov.metricCycleChart_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCycleChart_smooth

/-- info: 'Bogomolov.metricCycleChart_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCycleChart_open

/-- info: 'Bogomolov.metricDisk_lifted_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDisk_lifted_integral

/-- info: 'Bogomolov.metricJoint_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_lift

/-- info: 'Bogomolov.metricJoint_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_iterate

/-- info: 'Bogomolov.metricJoint_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_green

/-- info: 'Bogomolov.metricJoint_green_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_green_scale

/-- info: 'Bogomolov.metricJoint_green_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_green_error

/-- info: 'Bogomolov.signed_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signed_horizontal

/-- info: 'Bogomolov.geo_cycle_absorption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cycle_absorption

/-- info: 'Bogomolov.metricPiece_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPiece_mass

/-- info: 'Bogomolov.metricPiece_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPiece_bound

/-- info: 'Bogomolov.metricCycleChart_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCycleChart_area

/-- info: 'Bogomolov.metricCurve_pointwise_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCurve_pointwise_upper

/-- info: 'Bogomolov.metricJoint_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_analytic

/-- info: 'Bogomolov.metricJointFrame_analytic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJointFrame_analytic

/-- info: 'Bogomolov.metricJointFrame_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJointFrame_scale

/-- info: 'Bogomolov.metricJointFrame_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJointFrame_spec

/-- info: 'Bogomolov.metricJointFrame_levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJointFrame_levi

/-- info: 'Bogomolov.metricJoint_levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_levi

/-- info: 'Bogomolov.graphScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.graphScale_pos

/-- info: 'Bogomolov.endFamily_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.endFamily_regular

/-- info: 'Bogomolov.orbit_trace_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.orbit_trace_formula

/-- info: 'Bogomolov.squareBase_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareBase_nonzero

/-- info: 'Bogomolov.squareBase_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareBase_closed

/-- info: 'Bogomolov.squareBase_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareBase_family

/-- info: 'Bogomolov.geo_fatou_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_fatou_bound

/-- info: 'Bogomolov.geo_bad_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_bad_measure

/-- info: 'Bogomolov.metric_cycle_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_cycle_patch

/-- info: 'Bogomolov.MetricCyclePatch.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCyclePatch.compare

/-- info: 'Bogomolov.metric_cycle_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_cycle_limit

/-- info: 'Bogomolov.metricCellMeasure_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCellMeasure_finite

/-- info: 'Bogomolov.metricCellMeasure_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCellMeasure_mass

/-- info: 'Bogomolov.metricCellMeasure_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCellMeasure_regular

/-- info: 'Bogomolov.metricCellMeasure_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCellMeasure_mem

/-- info: 'Bogomolov.metricCellMeasure_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCellMeasure_integrable

/-- info: 'Bogomolov.metricCellMeasure_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCellMeasure_bound

/-- info: 'Bogomolov.metricCurve_laplacian_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCurve_laplacian_integrable

/-- info: 'Bogomolov.metricCurveCurvature_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCurveCurvature_integrable

/-- info: 'Bogomolov.metricCurveCurvature_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCurveCurvature_total

/-- info: 'Bogomolov.metricCurveCurvature_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCurveCurvature_radius

/-- info: 'Bogomolov.signed_surface_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signed_surface_dim

/-- info: 'Bogomolov.signed_curve_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signed_curve_degrees

/-- info: 'Bogomolov.square_cut_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.square_cut_degrees

/-- info: 'Bogomolov.square_cut_degrees_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.square_cut_degrees_real

/-- info: 'Bogomolov.raw_horizontal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.raw_horizontal_bound

/-- info: 'Bogomolov.arithPowerGood_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithPowerGood_measurable

/-- info: 'Bogomolov.arith_power_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_power_length

/-- info: 'Bogomolov.arith_power_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_power_estimate

/-- info: 'Bogomolov.metricCycleMeasure_preserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCycleMeasure_preserving

/-- info: 'Bogomolov.metricCycleMeasure_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCycleMeasure_cell

/-- info: 'Bogomolov.metricCycleMass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCycleMass_eq

/-- info: 'Bogomolov.metricRealComplex_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricRealComplex_isometry

/-- info: 'Bogomolov.metricCycleMass_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCycleMass_complex

/-- info: 'Bogomolov.geoCutWeight_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCutWeight_projection

/-- info: 'Bogomolov.geoMixedWeight_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoMixedWeight_one

/-- info: 'Bogomolov.geoMixedMoment_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoMixedMoment_one

/-- info: 'Bogomolov.metricDensity_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDensity_limit

/-- info: 'Bogomolov.metricDensity_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricDensity_test

/-- info: 'Bogomolov.SquareWeights.mass_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SquareWeights.mass_difference

/-- info: 'Bogomolov.SurfaceGramDegrees.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SurfaceGramDegrees.cut

/-- info: 'Bogomolov.arith_massGap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_massGap_eq

/-- info: 'Bogomolov.arith_massGap_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_massGap_exact

/-- info: 'Bogomolov.geo_segre_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_segre_closed

/-- info: 'Bogomolov.geo_segre_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_segre_integral

/-- info: 'Bogomolov.geo_sparse_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_sparse_orbit

/-- info: 'Bogomolov.geo_square_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_square_topology

/-- info: 'Bogomolov.geo_square_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_square_dimension

/-- info: 'Bogomolov.geo_sparse_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_sparse_square

/-- info: 'Bogomolov.graphScale_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.graphScale_tendsto

/-- info: 'Bogomolov.horizontalProfile_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.horizontalProfile_continuous

/-- info: 'Bogomolov.horizontalProfile_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.horizontalProfile_scale

/-- info: 'Bogomolov.rawHorizontal_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rawHorizontal_scale

/-- info: 'Bogomolov.rawHorizontal_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.rawHorizontal_limit

/-- info: 'Bogomolov.horizontalLeading_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.horizontalLeading_formula

/-- info: 'Bogomolov.archEuclidean_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.archEuclidean_rank

/-- info: 'Bogomolov.ProjectiveMetricModel.archAxes_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.archAxes_hermitian

/-- info: 'Bogomolov.ProjectiveMetricModel.sample_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.sample_periods

/-- info: 'Bogomolov.ProjectiveMetricModel.sample_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.sample_complex

/-- info: 'Bogomolov.ProjectiveMetricModel.sample_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.sample_prob

/-- info: 'Bogomolov.ProjectiveMetricModel.sample_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.sample_id

/-- info: 'Bogomolov.ProjectiveMetricModel.sample_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.sample_plane

/-- info: 'Bogomolov.ProjectiveMetricModel.sample_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.sample_diagonal

/-- info: 'Bogomolov.ProjectiveMetricModel.sample_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.sample_positive

/-- info: 'Bogomolov.ProjectiveMetricModel.sample_diagonal_of_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.sample_diagonal_of_charpoly

/-- info: 'Bogomolov.geo_smoothing_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_smoothing_nonneg

/-- info: 'Bogomolov.geo_log_l1_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_log_l1_bound

/-- info: 'Bogomolov.metricCoefSum_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCoefSum_homogeneous

/-- info: 'Bogomolov.metricCoefSum_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCoefSum_eval

/-- info: 'Bogomolov.metricPointFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPointFactor_pos

/-- info: 'Bogomolov.metricScaledEval_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricScaledEval_sum

/-- info: 'Bogomolov.metricScaledEval_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricScaledEval_sq

/-- info: 'Bogomolov.metricPolarization_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPolarization_complex

/-- info: 'Bogomolov.metricLocalGram_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLocalGram_continuous

/-- info: 'Bogomolov.arithSurfaceScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithSurfaceScale_pos

/-- info: 'Bogomolov.arith_orbit_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_orbit_scale

/-- info: 'Bogomolov.square_cut_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.square_cut_mass

/-- info: 'Bogomolov.square_cut_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.square_cut_relative

/-- info: 'Bogomolov.integral_segre_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integral_segre_square

/-- info: 'Bogomolov.dim_segre_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.dim_segre_square

/-- info: 'Bogomolov.square_regular_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.square_regular_complement

/-- info: 'Bogomolov.pairSet_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_lift

/-- info: 'Bogomolov.pairSet_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairSet_regular

/-- info: 'Bogomolov.horizontal_numeric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.horizontal_numeric

/-- info: 'Bogomolov.horizontal_cost_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.horizontal_cost_coefficient

/-- info: 'Bogomolov.horizontal_leading_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.horizontal_leading_bound

/-- info: 'Bogomolov.ProjectiveMetricModel.rotation_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.rotation_formula

/-- info: 'Bogomolov.ProjectiveMetricModel.mean_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.mean_realization

/-- info: 'Bogomolov.ProjectiveMetricModel.mean_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.mean_rational

/-- info: 'Bogomolov.ProjectiveMetricModel.mean_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.mean_transport

/-- info: 'Bogomolov.ProjectiveMetricModel.mean_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.mean_charpoly

/-- info: 'Bogomolov.geo_log_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_log_integrable

/-- info: 'Bogomolov.geoLap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLap_bound

/-- info: 'Bogomolov.geoLap_mul_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLap_mul_integrable

/-- info: 'Bogomolov.metricBergman_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBergman_nonneg

/-- info: 'Bogomolov.MetricOrthonormal.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricOrthonormal.integral

/-- info: 'Bogomolov.MetricOrthonormal.bergman_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricOrthonormal.bergman_bound

/-- info: 'Bogomolov.MetricOrthonormal.continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricOrthonormal.continuous

/-- info: 'Bogomolov.MetricOrthonormal.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricOrthonormal.mass

/-- info: 'Bogomolov.fundamental_of_bij' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.fundamental_of_bij

/-- info: 'Bogomolov.pairCell_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairCell_domain

/-- info: 'Bogomolov.pairCycle_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairCycle_image

/-- info: 'Bogomolov.pair_plane_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pair_plane_patch

/-- info: 'Bogomolov.pair_plane_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pair_plane_regular

/-- info: 'Bogomolov.band_rate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_rate_le

/-- info: 'Bogomolov.band_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_ratio_le

/-- info: 'Bogomolov.band_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_mass_le

/-- info: 'Bogomolov.band_horizontal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_horizontal_bound

/-- info: 'Bogomolov.ProjectiveMetricModel.sample_mean_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.sample_mean_periods

/-- info: 'Bogomolov.ProjectiveMetricModel.sample_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.sample_rational

/-- info: 'Bogomolov.metricFamily_regular_geo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_regular_geo

/-- info: 'Bogomolov.metricFamily_regular_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_regular_inverse

/-- info: 'Bogomolov.metricFamily_regular_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_regular_pair

/-- info: 'Bogomolov.metricFamily_model_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_model_dim

/-- info: 'Bogomolov.metricFamily_model_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_model_topology

/-- info: 'Bogomolov.GeoExtension.metricEndFamily_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.metricEndFamily_id

/-- info: 'Bogomolov.GeoExtension.metricEndFamily_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.metricEndFamily_embed

/-- info: 'Bogomolov.GeoExtension.metricEndFamily_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.metricEndFamily_degree

/-- info: 'Bogomolov.polarizationGram_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.polarizationGram_inner

/-- info: 'Bogomolov.periodTest_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.periodTest_zero

/-- info: 'Bogomolov.periodTest_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.periodTest_integral

/-- info: 'Bogomolov.geoLap_const_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLap_const_sub

/-- info: 'Bogomolov.geo_plelong_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_plelong_formula

/-- info: 'Bogomolov.metricBergmanDensity_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBergmanDensity_integrable

/-- info: 'Bogomolov.metricBergmanDensity_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBergmanDensity_bound

/-- info: 'Bogomolov.metricBergmanDensity_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBergmanDensity_upper

/-- info: 'Bogomolov.metricBergmanDensity_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBergmanDensity_mass

/-- info: 'Bogomolov.metricBergmanDensity_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBergmanDensity_limit

/-- info: 'Bogomolov.metricBergmanDensity_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBergmanDensity_test

/-- info: 'Bogomolov.pairDensity_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairDensity_measurable

/-- info: 'Bogomolov.pairCycle_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairCycle_area

/-- info: 'Bogomolov.pairCycle_area_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairCycle_area_real

/-- info: 'Bogomolov.horizontalLeading_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.horizontalLeading_scale

/-- info: 'Bogomolov.horizontalQuotient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.horizontalQuotient_eq

/-- info: 'Bogomolov.horizontalQuotient_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.horizontalQuotient_tendsto

/-- info: 'Bogomolov.arith_ratio_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_ratio_trace

/-- info: 'Bogomolov.ProjectiveFlag.mean_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveFlag.mean_scale

/-- info: 'Bogomolov.metricRepeatedUnion_id' does not depend on any axioms -/
#guard_msgs in
#print axioms Bogomolov.metricRepeatedUnion_id

/-- info: 'Bogomolov.metricRepeated_id' does not depend on any axioms -/
#guard_msgs in
#print axioms Bogomolov.metricRepeated_id

/-- info: 'Bogomolov.metricRepeated_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricRepeated_gram

/-- info: 'Bogomolov.metricRepeatedUnion_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricRepeatedUnion_gram

/-- info: 'Bogomolov.metricRepeatedUnion_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricRepeatedUnion_eq

/-- info: 'Bogomolov.metricRepeated_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricRepeated_degree

/-- info: 'Bogomolov.metricRepeatedUnion_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricRepeatedUnion_degree

/-- info: 'Bogomolov.geoConj_analytic_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoConj_analytic_periods

/-- info: 'Bogomolov.ProjectiveMetricModel.end_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.end_periods

/-- info: 'Bogomolov.ProjectiveMetricModel.end_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.end_rotation

/-- info: 'Bogomolov.ProjectiveMetricModel.period_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.period_functional

/-- info: 'Bogomolov.axisEnd_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.axisEnd_apply

/-- info: 'Bogomolov.gram_axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gram_axes

/-- info: 'Bogomolov.gram_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gram_eval

/-- info: 'Bogomolov.geoLeviBound_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLeviBound_nonneg

/-- info: 'Bogomolov.geoLeviTrace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLeviTrace_bound

/-- info: 'Bogomolov.geoLeviTrace_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLeviTrace_nonneg

/-- info: 'Bogomolov.geoLeviTrace_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLeviTrace_periodic

/-- info: 'Bogomolov.geoLeviTrace_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLeviTrace_one

/-- info: 'Bogomolov.geoLeviOperator_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLeviOperator_one

/-- info: 'Bogomolov.geoLeviTrace_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLeviTrace_local

/-- info: 'Bogomolov.metricLocalGram_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLocalGram_diag

/-- info: 'Bogomolov.metricLocalGram_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLocalGram_pair

/-- info: 'Bogomolov.metricLocalGram_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLocalGram_integrable

/-- info: 'Bogomolov.metricSectionGram_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionGram_pair

/-- info: 'Bogomolov.metricSectionGram_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionGram_sq

/-- info: 'Bogomolov.metricCellMeasure_integral_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCellMeasure_integral_pos

/-- info: 'Bogomolov.metricSectionGram_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionGram_posDef

/-- info: 'Bogomolov.pair_JJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pair_JJ

/-- info: 'Bogomolov.pair_Jleft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pair_Jleft

/-- info: 'Bogomolov.pair_Jorth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pair_Jorth

/-- info: 'Bogomolov.PairMetric.gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PairMetric.gram

/-- info: 'Bogomolov.pairForm_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairForm_lines

/-- info: 'Bogomolov.PairMetric.factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.PairMetric.factor

/-- info: 'Bogomolov.pairCycle_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairCycle_cell

/-- info: 'Bogomolov.pairCurve_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairCurve_mass

/-- info: 'Bogomolov.horizontal_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.horizontal_spectrum

/-- info: 'Bogomolov.metricSeries_first_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSeries_first_mixed

/-- info: 'Bogomolov.metricFamily_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_identity

/-- info: 'Bogomolov.metricFamilyGram_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamilyGram_identity

/-- info: 'Bogomolov.finite_of_lattice_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.finite_of_lattice_action

/-- info: 'Bogomolov.GeoExtension.realEnd_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.realEnd_injective

/-- info: 'Bogomolov.GeoExtension.finite_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.finite_end

/-- info: 'Bogomolov.endRing_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.endRing_finite

/-- info: 'Bogomolov.endRing_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.endRing_generators

/-- info: 'Bogomolov.canonical_compare_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonical_compare_degree

/-- info: 'Bogomolov.canonical_metric_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.canonical_metric_family

/-- info: 'Bogomolov.family_height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.family_height_le

/-- info: 'Bogomolov.weight_band_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.weight_band_limit

/-- info: 'Bogomolov.band_sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_sum_nonneg

/-- info: 'Bogomolov.band_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_sum_le

/-- info: 'Bogomolov.spectral_band_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.spectral_band_nonneg

/-- info: 'Bogomolov.GeoSectionData.lap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoSectionData.lap

/-- info: 'Bogomolov.GeoSectionData.lap_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoSectionData.lap_upper

/-- info: 'Bogomolov.GeoSectionData.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoSectionData.integrable

/-- info: 'Bogomolov.GeoSectionData.trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoSectionData.trace_bound

/-- info: 'Bogomolov.metricOrthonormalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrthonormalize

/-- info: 'Bogomolov.metricOrthonormalize_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrthonormalize_det

/-- info: 'Bogomolov.metricChangeSections_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChangeSections_homogeneous

/-- info: 'Bogomolov.metricChangeSections_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChangeSections_sum

/-- info: 'Bogomolov.metricSectionGram_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionGram_change

/-- info: 'Bogomolov.metricSectionGram_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionGram_orthonormal

/-- info: 'Bogomolov.metricSectionGram_orthonormalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionGram_orthonormalize

/-- info: 'Bogomolov.pairWeight_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairWeight_id

/-- info: 'Bogomolov.pairCell_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairCell_lintegral

/-- info: 'Bogomolov.pairCell_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairCell_measure

/-- info: 'Bogomolov.pair_orientation_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pair_orientation_exists

/-- info: 'Bogomolov.pairCurve_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairCurve_gram

/-- info: 'Bogomolov.positiveRound_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.positiveRound_pos

/-- info: 'Bogomolov.positiveRound_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.positiveRound_limit

/-- info: 'Bogomolov.WeightLimits.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.WeightLimits.total

/-- info: 'Bogomolov.integral_weight_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.integral_weight_limits

/-- info: 'Bogomolov.coefficient_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.coefficient_agreement

/-- info: 'Bogomolov.cone_field_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cone_field_finite

/-- info: 'Bogomolov.field_of_graphs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.field_of_graphs

/-- info: 'Bogomolov.simultaneous_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.simultaneous_model

/-- info: 'Bogomolov.gram_eval_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gram_eval_self

/-- info: 'Bogomolov.gram_eval_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gram_eval_factor

/-- info: 'Bogomolov.spectral_gram_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.spectral_gram_bound

/-- info: 'Bogomolov.spectral_gram_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.spectral_gram_limit

/-- info: 'Bogomolov.geoLeviTrace_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLeviTrace_integrable

/-- info: 'Bogomolov.GeoSectionData.plelong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoSectionData.plelong

/-- info: 'Bogomolov.GeoSectionData.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoSectionData.formula

/-- info: 'Bogomolov.metricPermutation_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPermutation_moved

/-- info: 'Bogomolov.metricComplexDet_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricComplexDet_deriv

/-- info: 'Bogomolov.metricLogGram_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLogGram_deriv

/-- info: 'Bogomolov.metricLogGram_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLogGram_change

/-- info: 'Bogomolov.pair_plane_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pair_plane_ae

/-- info: 'Bogomolov.pairCell_periodic_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairCell_periodic_integral

/-- info: 'Bogomolov.pairMixedMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairMixedMoment

/-- info: 'Bogomolov.WeightLimits.first_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.WeightLimits.first_product

/-- info: 'Bogomolov.WeightLimits.second_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.WeightLimits.second_product

/-- info: 'Bogomolov.WeightLimits.mixed_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.WeightLimits.mixed_product

/-- info: 'Bogomolov.WeightLimits.signedMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.WeightLimits.signedMass

/-- info: 'Bogomolov.WeightLimits.splitMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.WeightLimits.splitMass

/-- info: 'Bogomolov.arith_relative_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_relative_tendsto

/-- info: 'Bogomolov.WeightLimits.massGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.WeightLimits.massGap

/-- info: 'Bogomolov.arith_mapped_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_mapped_pair

/-- info: 'Bogomolov.arith_reparam_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_reparam_add

/-- info: 'Bogomolov.ConeOver.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ConeOver.solution

/-- info: 'Bogomolov.ActionField.law_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.law_map

/-- info: 'Bogomolov.ActionField.representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.representative

/-- info: 'Bogomolov.gram_axis_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gram_axis_action

/-- info: 'Bogomolov.gram_trace_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gram_trace_formula

/-- info: 'Bogomolov.band_trace_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.band_trace_limit

/-- info: 'Bogomolov.metricCell_exponential_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCell_exponential_derivative

/-- info: 'Bogomolov.metricLocalGram_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLocalGram_weight

/-- info: 'Bogomolov.metricSectionGram_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionGram_deriv

/-- info: 'Bogomolov.metricSectionRate_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionRate_trace

/-- info: 'Bogomolov.ActionField.fiberPoint_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.fiberPoint_coords

/-- info: 'Bogomolov.ActionField.fiberMap_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.fiberMap_coords

/-- info: 'Bogomolov.ActionField.fiberMap_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.fiberMap_scale

/-- info: 'Bogomolov.ActionField.fiberMap_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.fiberMap_generator

/-- info: 'Bogomolov.GeoExtension.end_eval_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.end_eval_formula

/-- info: 'Bogomolov.ActionField.fiberMap_intertwines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.fiberMap_intertwines

/-- info: 'Bogomolov.arithAxisTrace_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithAxisTrace_eval

/-- info: 'Bogomolov.arithBlockTrace_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithBlockTrace_eval

/-- info: 'Bogomolov.arith_band_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_band_sum

/-- info: 'Bogomolov.arith_band_pair_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_band_pair_sum

/-- info: 'Bogomolov.arithAxisTrace_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithAxisTrace_limit

/-- info: 'Bogomolov.arithBlockTrace_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithBlockTrace_limit

/-- info: 'Bogomolov.metricSectionLog_deriv_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionLog_deriv_unit

/-- info: 'Bogomolov.metricHilbertLog_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHilbertLog_deriv

/-- info: 'Bogomolov.metricHilbertLog_differentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHilbertLog_differentiable

/-- info: 'Bogomolov.metricHilbertLog_deriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHilbertLog_deriv_bound

/-- info: 'Bogomolov.metricHilbertLog_deriv_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHilbertLog_deriv_limit

/-- info: 'Bogomolov.SquareWeights.productScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SquareWeights.productScale_pos

/-- info: 'Bogomolov.WeightLimits.absoluteGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.WeightLimits.absoluteGap

/-- info: 'Bogomolov.arith_spectral_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_spectral_gaps

/-- info: 'Bogomolov.metric_variation_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_variation_limit

/-- info: 'Bogomolov.metricCurveCurvature_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCurveCurvature_test

/-- info: 'Bogomolov.metricCurveCurvature_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCurveCurvature_segment

/-- info: 'Bogomolov.metricHilbertLog_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHilbertLog_limit

/-- info: 'Bogomolov.ProjectiveMetricModel.unitMean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.unitMean_eq

/-- info: 'Bogomolov.ProjectiveMetricModel.sample_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.sample_trace

/-- info: 'Bogomolov.ProjectiveMetricModel.unitMean_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.unitMean_trace

/-- info: 'Bogomolov.ProjectiveMetricModel.unitMean_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.unitMean_frame

/-- info: 'Bogomolov.ProjectiveMetricModel.square_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.square_relative

/-- info: 'Bogomolov.ProjectiveMetricModel.square_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.square_mass

/-- info: 'Bogomolov.ProjectiveMetricModel.square_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.square_error

/-- info: 'Bogomolov.ProjectiveMetricModel.spectral_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.spectral_gaps

/-- info: 'Bogomolov.metricScaledEval_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricScaledEval_bdd

/-- info: 'Bogomolov.metricSectionSup_le_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionSup_le_point

/-- info: 'Bogomolov.metricSectionSup_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionSup_upper

/-- info: 'Bogomolov.metricSectionSup_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionSup_nonneg

/-- info: 'Bogomolov.metricScaledEval_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricScaledEval_smul

/-- info: 'Bogomolov.metricSectionSup_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionSup_scale

/-- info: 'Bogomolov.metricSectionSup_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSectionSup_triangle

/-- info: 'Bogomolov.square_cut_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.square_cut_regular

/-- info: 'Bogomolov.square_cut_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.square_cut_dimension

/-- info: 'Bogomolov.ProjectiveMetricModel.raw_square_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.raw_square_index

/-- info: 'Bogomolov.metric_det_entry_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_det_entry_bound

/-- info: 'Bogomolov.metricLogGram_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLogGram_one

/-- info: 'Bogomolov.metric_unit_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_unit_entry

/-- info: 'Bogomolov.metricGauge_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGauge_upper

/-- info: 'Bogomolov.metricGauge_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGauge_lower

/-- info: 'Bogomolov.arith_horizontalScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_horizontalScale_pos

/-- info: 'Bogomolov.arithIndexScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithIndexScale_pos

/-- info: 'Bogomolov.arith_index_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_index_scale

/-- info: 'Bogomolov.ProjectiveMetricModel.normalized_square_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.normalized_square_index

/-- info: 'Bogomolov.metric_rank_log_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_rank_log_limit

/-- info: 'Bogomolov.metric_rank_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_rank_comparison

/-- info: 'Bogomolov.metricGauge_Hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGauge_Hilbert

/-- info: 'Bogomolov.metricGauge_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGauge_variation

/-- info: 'Bogomolov.arith_cell_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_cell_mass

/-- info: 'Bogomolov.arith_pair_cell_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_pair_cell_mass

/-- info: 'Bogomolov.arith_orbit_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_orbit_normalize

/-- info: 'Bogomolov.arith_square_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_square_normalize

/-- info: 'Bogomolov.ProjectiveMetricModel.square_weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.square_weighted_bound

/-- info: 'Bogomolov.ProjectiveMetricModel.weightedIndex_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.weightedIndex_limit

/-- info: 'Bogomolov.SeriesChart.metricPolynomial_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricPolynomial_exists

/-- info: 'Bogomolov.SeriesChart.metricLift_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricLift_homogeneous

/-- info: 'Bogomolov.SeriesChart.metricLift_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricLift_eval

/-- info: 'Bogomolov.SeriesChart.metricLift_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricLift_independent

/-- info: 'Bogomolov.SeriesChart.metricLift_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricLift_section

/-- info: 'Bogomolov.SeriesChart.metricLift_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricLift_column

/-- info: 'Bogomolov.ProjectiveMetricModel.square_slice_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.square_slice_limit

/-- info: 'Bogomolov.arith_graph_error_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_graph_error_small

/-- info: 'Bogomolov.arith_index_leading_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_index_leading_limit

/-- info: 'Bogomolov.metricFiberImage_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFiberImage_closure

/-- info: 'Bogomolov.MetricFiberImage.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricFiberImage.cover

/-- info: 'Bogomolov.GeoExtension.metricFiberImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.metricFiberImage

/-- info: 'Bogomolov.SeriesChart.metricLift_independent_of_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricLift_independent_of_image

/-- info: 'Bogomolov.arithFiber_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_closed

/-- info: 'Bogomolov.arithFiber_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_iff

/-- info: 'Bogomolov.arithFiber_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_preimage

/-- info: 'Bogomolov.arithFiber_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_image

/-- info: 'Bogomolov.arithFiber_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_continuous

/-- info: 'Bogomolov.arithFiber_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_integral

/-- info: 'Bogomolov.arithFiber_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_proper

/-- info: 'Bogomolov.arithFiber_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_hilbert

/-- info: 'Bogomolov.arithFiber_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_dimension

/-- info: 'Bogomolov.arithFiber_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_degree

/-- info: 'Bogomolov.metricGauge_column_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGauge_column_bound

/-- info: 'Bogomolov.metricGreen_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGreen_error

/-- info: 'Bogomolov.metricPointFactor_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPointFactor_exp

/-- info: 'Bogomolov.metricScaledEval_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricScaledEval_point

/-- info: 'Bogomolov.metricScaledEval_arch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricScaledEval_arch

/-- info: 'Bogomolov.metricScaledEval_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricScaledEval_original

/-- info: 'Bogomolov.SeriesChart.metricGauge_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricGauge_point

/-- info: 'Bogomolov.SeriesChart.metricGauge_baseline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricGauge_baseline

/-- info: 'Bogomolov.ActionField.placeMap_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeMap_coords

/-- info: 'Bogomolov.ActionField.placeMap_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeMap_scale

/-- info: 'Bogomolov.ActionField.placeMap_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeMap_end

/-- info: 'Bogomolov.ActionField.placeLocus_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeLocus_image

/-- info: 'Bogomolov.ActionField.placeLocus_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeLocus_eq

/-- info: 'Bogomolov.ActionField.fixed_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.fixed_image

/-- info: 'Bogomolov.ActionField.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.total_image

/-- info: 'Bogomolov.ActionField.placeLocus_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeLocus_proper

/-- info: 'Bogomolov.ActionField.placeLocus_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeLocus_dimension

/-- info: 'Bogomolov.ActionField.placeLocus_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeLocus_degree

/-- info: 'Bogomolov.ComplexGauge.conjugate_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.conjugate_size

/-- info: 'Bogomolov.ComplexGauge.conjugate_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.conjugate_det

/-- info: 'Bogomolov.ComplexGauge.conjugate_logDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ComplexGauge.conjugate_logDet

/-- info: 'Bogomolov.metricChartLog_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricChartLog_conj

/-- info: 'Bogomolov.metricPairedGauge_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPairedGauge_embedding

/-- info: 'Bogomolov.metricPairedGauge_logDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPairedGauge_logDet

/-- info: 'Bogomolov.metricPairedGauge_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPairedGauge_shift

/-- info: 'Bogomolov.metricPairedGauge_shift_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPairedGauge_shift_lower

/-- info: 'Bogomolov.metricPairedGauge_shift_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPairedGauge_shift_change

/-- info: 'Bogomolov.arith_square_curve_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_square_curve_proper

/-- info: 'Bogomolov.ActionField.placePair_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placePair_apply

/-- info: 'Bogomolov.ActionField.placePair_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placePair_coords

/-- info: 'Bogomolov.ActionField.placePair_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placePair_scale

/-- info: 'Bogomolov.ActionField.placeSquare_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeSquare_image

/-- info: 'Bogomolov.ActionField.placeSquare_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeSquare_proper

/-- info: 'Bogomolov.ActionField.placeSquare_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeSquare_dimension

/-- info: 'Bogomolov.ActionField.placeSquare_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeSquare_degree

/-- info: 'Bogomolov.ActionField.placeSquare_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeSquare_curve

/-- info: 'Bogomolov.arithRestrict_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithRestrict_mk

/-- info: 'Bogomolov.arithRestrict_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithRestrict_comp

/-- info: 'Bogomolov.arith_archMean_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_archMean_restrict

/-- info: 'Bogomolov.arith_aligned_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_aligned_place

/-- info: 'Bogomolov.arith_aligned_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_aligned_unique

/-- info: 'Bogomolov.arith_aligned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_aligned_eq

/-- info: 'Bogomolov.MetricFiberImage.locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricFiberImage.locus

/-- info: 'Bogomolov.MetricFiberImage.hilbert_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricFiberImage.hilbert_eq

/-- info: 'Bogomolov.MetricFiberImage.dimension_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricFiberImage.dimension_eq

/-- info: 'Bogomolov.MetricFiberImage.degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricFiberImage.degree_eq

/-- info: 'Bogomolov.MetricCurvePlace.error_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCurvePlace.error_default

/-- info: 'Bogomolov.MetricCurvePlace.nonneg_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCurvePlace.nonneg_small

/-- info: 'Bogomolov.MetricCurvePlace.gauge_baseline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCurvePlace.gauge_baseline

/-- info: 'Bogomolov.MetricCurvePlace.gauge_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCurvePlace.gauge_point

/-- info: 'Bogomolov.MetricCurvePlace.gauge_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCurvePlace.gauge_limit

/-- info: 'Bogomolov.arithFiber_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_mono

/-- info: 'Bogomolov.arithFiber_secondary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_secondary

/-- info: 'Bogomolov.arithFiber_secondary_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_secondary_hilbert

/-- info: 'Bogomolov.arithFiber_scale_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_scale_power

/-- info: 'Bogomolov.arithFiber_scale_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_scale_diagonal

/-- info: 'Bogomolov.arithAbove_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithAbove_restrict

/-- info: 'Bogomolov.arithAbove_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithAbove_place

/-- info: 'Bogomolov.arithMeanOver_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithMeanOver_base

/-- info: 'Bogomolov.arithMeanOver_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithMeanOver_compare

/-- info: 'Bogomolov.arithAbove_tower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithAbove_tower

/-- info: 'Bogomolov.arithMeanOver_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithMeanOver_extension

/-- info: 'Bogomolov.metricGaugeSystem_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGaugeSystem_embedding

/-- info: 'Bogomolov.metricGaugeSystem_baseline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGaugeSystem_baseline

/-- info: 'Bogomolov.metricGaugeSystem_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGaugeSystem_radius

/-- info: 'Bogomolov.metricGaugeSystem_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGaugeSystem_change

/-- info: 'Bogomolov.metricGaugeSystem_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGaugeSystem_floor

/-- info: 'Bogomolov.arithFiber_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_subset

/-- info: 'Bogomolov.arithFiber_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_contains

/-- info: 'Bogomolov.arithFiber_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_vanish

/-- info: 'Bogomolov.arithFiber_nonvanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_nonvanish

/-- info: 'Bogomolov.arithFiber_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_cut

/-- info: 'Bogomolov.arithFiber_first_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFiber_first_degree

/-- info: 'Bogomolov.SeriesChart.metricIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricIndependent

/-- info: 'Bogomolov.SeriesChart.metricExpansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricExpansion

/-- info: 'Bogomolov.SeriesChart.metric_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metric_transfer

/-- info: 'Bogomolov.SeriesChart.metric_transfer_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metric_transfer_poly

/-- info: 'Bogomolov.SeriesChart.metricLift_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metricLift_transfer

/-- info: 'Bogomolov.SeriesChart.metric_transfer_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SeriesChart.metric_transfer_zero

/-- info: 'Bogomolov.metricCone_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCone_transfer

/-- info: 'Bogomolov.ActionField.placeOrbit_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeOrbit_scale

/-- info: 'Bogomolov.ActionField.placeOrbit_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeOrbit_image

/-- info: 'Bogomolov.ActionField.placeOrbit_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeOrbit_cut

/-- info: 'Bogomolov.ActionField.placeEnd_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeEnd_scale

/-- info: 'Bogomolov.arithPlaceEnd_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithPlaceEnd_regular

/-- info: 'Bogomolov.ActionField.placeLocus_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeLocus_first

/-- info: 'Bogomolov.ArchBound.of_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArchBound.of_conjugate

/-- info: 'Bogomolov.metricGaugeProduct_places' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGaugeProduct_places

/-- info: 'Bogomolov.arith_segre_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_segre_closure

/-- info: 'Bogomolov.arith_pair_image' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_pair_image

/-- info: 'Bogomolov.ActionField.placeSquare_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeSquare_prod

/-- info: 'Bogomolov.ActionField.placeLocus_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeLocus_sub

/-- info: 'Bogomolov.ActionField.placeSquare_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeSquare_sub

/-- info: 'Bogomolov.metric_outer_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_outer_components

/-- info: 'Bogomolov.MetricCurvePlace.pairs_of_same_locus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCurvePlace.pairs_of_same_locus

/-- info: 'Bogomolov.MetricCurvePlace.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCurvePlace.product

/-- info: 'Bogomolov.GeoExtension.subvar_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.subvar_prod

/-- info: 'Bogomolov.GeoExtension.segre_secondary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoExtension.segre_secondary

/-- info: 'Bogomolov.ActionField.placeLocus_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeLocus_univ

/-- info: 'Bogomolov.ActionField.placeSquare_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeSquare_univ

/-- info: 'Bogomolov.metricGaugeSystem_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGaugeSystem_product

/-- info: 'Bogomolov.metricLocalGauge_estimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLocalGauge_estimates

/-- info: 'Bogomolov.arithIndex_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithIndex_coord

/-- info: 'Bogomolov.arithRows_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithRows_scale

/-- info: 'Bogomolov.arithRows_coord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithRows_coord_eq

/-- info: 'Bogomolov.arithRows_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithRows_full

/-- info: 'Bogomolov.sectionSet_coordNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.sectionSet_coordNorm

/-- info: 'Bogomolov.MetricCurvePlace.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCurvePlace.midpoint

/-- info: 'Bogomolov.MetricCurvePlace.hermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCurvePlace.hermitian

/-- info: 'Bogomolov.MetricCurvePlace.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCurvePlace.bound

/-- info: 'Bogomolov.metricGaugeSystem_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGaugeSystem_bound

/-- info: 'Bogomolov.arithFullBase_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFullBase_nonzero

/-- info: 'Bogomolov.arithFullBase_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFullBase_inverse

/-- info: 'Bogomolov.arithFullBase_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFullBase_regular

/-- info: 'Bogomolov.arith_law_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_law_rows

/-- info: 'Bogomolov.arith_square_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_square_rows

/-- info: 'Bogomolov.arithOrientGauge_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithOrientGauge_det

/-- info: 'Bogomolov.arithChartLog_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithChartLog_place

/-- info: 'Bogomolov.arithOrientedSystem_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithOrientedSystem_shift

/-- info: 'Bogomolov.arithOrientedSystem_baseline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithOrientedSystem_baseline

/-- info: 'Bogomolov.arithOrientedSystem_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithOrientedSystem_floor

/-- info: 'Bogomolov.MetricPresentation.topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.topology

/-- info: 'Bogomolov.MetricPresentation.proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.proper

/-- info: 'Bogomolov.MetricPresentation.dimension_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.dimension_eq

/-- info: 'Bogomolov.MetricPresentation.hermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.hermitian

/-- info: 'Bogomolov.MetricPresentation.change_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.change_apply

/-- info: 'Bogomolov.MetricPresentation.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.uniform

/-- info: 'Bogomolov.MetricPresentation.change_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.change_period

/-- info: 'Bogomolov.MetricPresentation.change_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.change_rotation

/-- info: 'Bogomolov.MetricPresentation.pull_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.pull_periodic

/-- info: 'Bogomolov.MetricPresentation.fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.fiber

/-- info: 'Bogomolov.MetricPresentation.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.paired

/-- info: 'Bogomolov.arithPlaceBase_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithPlaceBase_index

/-- info: 'Bogomolov.arithFullPlaceBase_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFullPlaceBase_regular

/-- info: 'Bogomolov.arithFullPlaceBase_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithFullPlaceBase_nonzero

/-- info: 'Bogomolov.ActionField.placeLaw_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeLaw_scale

/-- info: 'Bogomolov.ActionField.placeOrbitPair_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeOrbitPair_scale

/-- info: 'Bogomolov.ActionField.fullPlaceBase_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.fullPlaceBase_scale

/-- info: 'Bogomolov.ActionField.placeBase_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeBase_scale

/-- info: 'Bogomolov.ActionField.placeBase_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeBase_full

/-- info: 'Bogomolov.arithOrientedSystem_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithOrientedSystem_product

/-- info: 'Bogomolov.metricUniform_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricUniform_unique

/-- info: 'Bogomolov.metricJoint_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_tangent

/-- info: 'Bogomolov.metricJoint_presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_presentation

/-- info: 'Bogomolov.squareImag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.squareImag

/-- info: 'Bogomolov.pairChange_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairChange_inner

/-- info: 'Bogomolov.pairChange_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairChange_block

/-- info: 'Bogomolov.pairChange_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairChange_blocks

/-- info: 'Bogomolov.pairChange_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.pairChange_mass

/-- info: 'Bogomolov.arithPlaceBase_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithPlaceBase_regular

/-- info: 'Bogomolov.ActionField.placeBase_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeBase_nonzero

/-- info: 'Bogomolov.ActionField.placeBase_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeBase_norm

/-- info: 'Bogomolov.ActionField.placeBase_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeBase_topology

/-- info: 'Bogomolov.ActionField.placeBase_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeBase_image

/-- info: 'Bogomolov.ActionField.placeBase_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeBase_hilbert

/-- info: 'Bogomolov.ActionField.placeBase_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeBase_cut

/-- info: 'Bogomolov.arithLocalGauge_estimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithLocalGauge_estimates

/-- info: 'Bogomolov.arithLocalGauge_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithLocalGauge_entry

/-- info: 'Bogomolov.GeoCutModel.sectionSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoCutModel.sectionSet_eq

/-- info: 'Bogomolov.MetricPresentation.cutWeight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cutWeight_pos

/-- info: 'Bogomolov.MetricPresentation.cut_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cut_exp

/-- info: 'Bogomolov.MetricPresentation.cut_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cut_eval

/-- info: 'Bogomolov.MetricPresentation.cut_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cut_smooth

/-- info: 'Bogomolov.MetricPresentation.cut_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cut_coord

/-- info: 'Bogomolov.MetricPresentation.cut_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cut_bound

/-- info: 'Bogomolov.MetricPresentation.cut_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cut_generic

/-- info: 'Bogomolov.metricFamily_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricFamily_sections

/-- info: 'Bogomolov.metricJoint_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_sections

/-- info: 'Bogomolov.metricJointMap_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJointMap_rows

/-- info: 'Bogomolov.metricOrbitMap_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitMap_sum

/-- info: 'Bogomolov.metricJointMap_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJointMap_sections

/-- info: 'Bogomolov.metricNodeR_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNodeR_lower

/-- info: 'Bogomolov.metricNodeSize_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNodeSize_bound

/-- info: 'Bogomolov.metricNode_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNode_sections

/-- info: 'Bogomolov.MetricPresentation.cut_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cut_operator

/-- info: 'Bogomolov.MetricPresentation.cut_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cut_log

/-- info: 'Bogomolov.MetricPresentation.cut_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cut_rotation

/-- info: 'Bogomolov.MetricPresentation.cut_levi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cut_levi

/-- info: 'Bogomolov.MetricPresentation.cut_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.cut_model

/-- info: 'Bogomolov.metricPair_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPair_regular

/-- info: 'Bogomolov.metricSign_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSign_regular

/-- info: 'Bogomolov.metricSlot_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSlot_regular

/-- info: 'Bogomolov.metricJointMap_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJointMap_regular

/-- info: 'Bogomolov.metricNode_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNode_regular

/-- info: 'Bogomolov.metricSlotMap_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSlotMap_natural

/-- info: 'Bogomolov.metricNodeMap_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNodeMap_natural

/-- info: 'Bogomolov.metricNode_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNode_natural

/-- info: 'Bogomolov.metricJoint_cutModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJoint_cutModel

/-- info: 'Bogomolov.metricSlotLin_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSlotLin_apply

/-- info: 'Bogomolov.metricNodeLin_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNodeLin_apply

/-- info: 'Bogomolov.metricNodeLin_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNodeLin_uniform

/-- info: 'Bogomolov.metricJointLin_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJointLin_orbit

/-- info: 'Bogomolov.metricProduct_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricProduct_norm

/-- info: 'Bogomolov.metricSlotLin_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSlotLin_energy

/-- info: 'Bogomolov.metricNodeLin_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNodeLin_energy

/-- info: 'Bogomolov.metricNodeEnergy_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNodeEnergy_lower

/-- info: 'Bogomolov.metricNodeEnergy_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNodeEnergy_step

/-- info: 'Bogomolov.metricOrbitAxes_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitAxes_coord

/-- info: 'Bogomolov.metricOrbitAxes_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitAxes_sections

/-- info: 'Bogomolov.metricOrbitAxes_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitAxes_rows

/-- info: 'Bogomolov.metricOrbitLin_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitLin_inner

/-- info: 'Bogomolov.metricOrbitLin_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitLin_uniform

/-- info: 'Bogomolov.metricOrbit_cutModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbit_cutModel

/-- info: 'Bogomolov.metricNode_presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNode_presentation

/-- info: 'Bogomolov.metricNode_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNode_extension

/-- info: 'Bogomolov.SurfaceRows.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SurfaceRows.add

/-- info: 'Bogomolov.metricBorel_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBorel_image

/-- info: 'Bogomolov.MetricPresentation.area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.area

/-- info: 'Bogomolov.MetricPresentation.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.integral

/-- info: 'Bogomolov.MetricPresentation.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.integrable

/-- info: 'Bogomolov.jointLin_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jointLin_inner

/-- info: 'Bogomolov.jointLin_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jointLin_gram

/-- info: 'Bogomolov.geo_change_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_change_uniform

/-- info: 'Bogomolov.geo_change_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_change_period

/-- info: 'Bogomolov.geo_change_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_change_area

/-- info: 'Bogomolov.geo_change_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_change_integral

/-- info: 'Bogomolov.geo_change_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_change_integrable

/-- info: 'Bogomolov.metricAreaScale_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricAreaScale_disc

/-- info: 'Bogomolov.metricAreaScale_conformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricAreaScale_conformal

/-- info: 'Bogomolov.MetricPresentation.scaled_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.scaled_disc

/-- info: 'Bogomolov.MetricPresentation.dilation_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.dilation_disc

/-- info: 'Bogomolov.MetricPresentation.image_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.image_disc

/-- info: 'Bogomolov.jointMap_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jointMap_natural

/-- info: 'Bogomolov.jointMap_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jointMap_uniform

/-- info: 'Bogomolov.jointMap_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jointMap_rows

/-- info: 'Bogomolov.jointMap_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jointMap_signed

/-- info: 'Bogomolov.jointMap_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.jointMap_split

/-- info: 'Bogomolov.geoLeviChange_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoLeviChange_inner

/-- info: 'Bogomolov.geo_change_imag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_change_imag

/-- info: 'Bogomolov.geo_change_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_change_periodic

/-- info: 'Bogomolov.geo_change_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_change_plane

/-- info: 'Bogomolov.GeoSectionData.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoSectionData.change

/-- info: 'Bogomolov.metricSecond_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSecond_change

/-- info: 'Bogomolov.MetricPresentation.dilation_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.dilation_trace

/-- info: 'Bogomolov.MetricPresentation.laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.laplacian

/-- info: 'Bogomolov.surfaceRows_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.surfaceRows_coords

/-- info: 'Bogomolov.SurfaceRows.realizeOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SurfaceRows.realizeOver

/-- info: 'Bogomolov.SurfaceRows.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.SurfaceRows.realize

/-- info: 'Bogomolov.arithSurfaceGram_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithSurfaceGram_scale

/-- info: 'Bogomolov.geoRank_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRank_apply

/-- info: 'Bogomolov.geoPairRank_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairRank_apply

/-- info: 'Bogomolov.geoRankUpdate_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankUpdate_apply

/-- info: 'Bogomolov.geoRank_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRank_orthogonal

/-- info: 'Bogomolov.geoRank_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRank_trace

/-- info: 'Bogomolov.geoRank_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRank_det

/-- info: 'Bogomolov.geoRankUpdate_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankUpdate_det

/-- info: 'Bogomolov.metricLaplacian_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLaplacian_periodic

/-- info: 'Bogomolov.MetricPresentation.regular_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.regular_ae

/-- info: 'Bogomolov.MetricPresentation.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.energy

/-- info: 'Bogomolov.MetricPresentation.integrable_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.integrable_test

/-- info: 'Bogomolov.MetricPresentation.variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.variation

/-- info: 'Bogomolov.surfaceEnd_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.surfaceEnd_uniform

/-- info: 'Bogomolov.surfaceEnd_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.surfaceEnd_rows

/-- info: 'Bogomolov.geoPairRank_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairRank_symmetric

/-- info: 'Bogomolov.geoPairRank_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairRank_square

/-- info: 'Bogomolov.geoRankUpdate_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankUpdate_inner

/-- info: 'Bogomolov.geoRank_orthogonal_imag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRank_orthogonal_imag

/-- info: 'Bogomolov.geoRankUpdate_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankUpdate_complex

/-- info: 'Bogomolov.geoRankCoefficient_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankCoefficient_pos

/-- info: 'Bogomolov.geoRankChange_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankChange_gram

/-- info: 'Bogomolov.metricSecondBound_of_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSecondBound_of_unit

/-- info: 'Bogomolov.metricSecond_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSecond_admissible

/-- info: 'Bogomolov.metricSecondBound_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSecondBound_exists

/-- info: 'Bogomolov.metricCurve_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCurve_admissible

/-- info: 'Bogomolov.MetricPresentation.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricPresentation.admissible

/-- info: 'Bogomolov.geoRankUpdate_subspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankUpdate_subspace

/-- info: 'Bogomolov.geoRankChange_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankChange_area

/-- info: 'Bogomolov.metricBlock_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBlock_apply

/-- info: 'Bogomolov.metricBlock_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBlock_inner

/-- info: 'Bogomolov.metricLineBlock_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLineBlock_energy

/-- info: 'Bogomolov.metricLineBlock_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLineBlock_trace

/-- info: 'Bogomolov.geoPairRank_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairRank_project

/-- info: 'Bogomolov.geoPairRank_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPairRank_solve

/-- info: 'Bogomolov.geoPulledProjection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPulledProjection_eq

/-- info: 'Bogomolov.geoRankChange_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankChange_projection

/-- info: 'Bogomolov.metricSquare_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSquare_hermitian

/-- info: 'Bogomolov.metricNode_dilation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNode_dilation

/-- info: 'Bogomolov.metricNode_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNode_variation

/-- info: 'Bogomolov.geoRank_project_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRank_project_norm

/-- info: 'Bogomolov.geoCutWeight_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCutWeight_rank

/-- info: 'Bogomolov.geoMixedWeight_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoMixedWeight_rank

/-- info: 'Bogomolov.geoPulledProjection_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoPulledProjection_trace

/-- info: 'Bogomolov.geoRankChange_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankChange_trace

/-- info: 'Bogomolov.metricNode_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNode_admissible

/-- info: 'Bogomolov.metricNode_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricNode_pair

/-- info: 'Bogomolov.geoRotation_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRotation_square

/-- info: 'Bogomolov.geoRankAxis_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankAxis_hermitian

/-- info: 'Bogomolov.geoRankAxis_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankAxis_area

/-- info: 'Bogomolov.geoRankAxis_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankAxis_trace

/-- info: 'Bogomolov.geoRankAxis_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankAxis_bound

/-- info: 'Bogomolov.ProjectiveMetricModel.metric_line_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.metric_line_uniform

/-- info: 'Bogomolov.metricPairExtension_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPairExtension_closure

/-- info: 'Bogomolov.ProjectiveMetricModel.metric_line_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.metric_line_pair

/-- info: 'Bogomolov.geo_integral_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_integral_affine

/-- info: 'Bogomolov.geoCutWeight_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoCutWeight_smul

/-- info: 'Bogomolov.geoMixedWeight_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoMixedWeight_smul

/-- info: 'Bogomolov.geoRankAxis_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankAxis_moment

/-- info: 'Bogomolov.geoRankAxis_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankAxis_mixed

/-- info: 'Bogomolov.metricLength_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLength_exists

/-- info: 'Bogomolov.metricLength_error_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLength_error_limit

/-- info: 'Bogomolov.metricLength_test_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLength_test_size

/-- info: 'Bogomolov.ProjectiveMetricModel.metric_line_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.metric_line_error

/-- info: 'Bogomolov.ProjectiveMetricModel.metric_line_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.metric_line_second

/-- info: 'Bogomolov.ProjectiveMetricModel.metric_line_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.metric_line_constants

/-- info: 'Bogomolov.geo_log_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_log_error_bound

/-- info: 'Bogomolov.geoRankAxis_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRankAxis_l1

/-- info: 'Bogomolov.ActionField.placeSquare_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ActionField.placeSquare_eq

/-- info: 'Bogomolov.ProjectiveMetricModel.lineValueAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.lineValueAt_eq

/-- info: 'Bogomolov.ProjectiveMetricModel.lineAverageOver_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.lineAverageOver_extension

/-- info: 'Bogomolov.ProjectiveMetricModel.lineAverageOver_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.lineAverageOver_compare

/-- info: 'Bogomolov.metricSquareWeight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSquareWeight_bound

/-- info: 'Bogomolov.Trig.square_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.square_left

/-- info: 'Bogomolov.Trig.square_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.Trig.square_right

/-- info: 'Bogomolov.metricSquare_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSquare_periods

/-- info: 'Bogomolov.metricSquareWeight_trig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSquareWeight_trig

/-- info: 'Bogomolov.ProjectiveMetricModel.metric_square_trig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.metric_square_trig

/-- info: 'Bogomolov.ProjectiveMetricModel.metric_square_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.metric_square_constants

/-- info: 'Bogomolov.geoRank_one_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRank_one_side

/-- info: 'Bogomolov.arithCutField_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithCutField_le

/-- info: 'Bogomolov.arithCutField_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithCutField_cone

/-- info: 'Bogomolov.arith_node_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_node_charts

/-- info: 'Bogomolov.ProjectiveMetricModel.lineAverage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.lineAverage_eq

/-- info: 'Bogomolov.ProjectiveMetricModel.lineAverage_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.lineAverage_compare

/-- info: 'Bogomolov.geoRank_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRank_negative

/-- info: 'Bogomolov.geo_two_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_two_sides

/-- info: 'Bogomolov.geoRank_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRank_approx

/-- info: 'Bogomolov.arith_vanishing_precision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_vanishing_precision

/-- info: 'Bogomolov.arithMeanOver_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arithMeanOver_div

/-- info: 'Bogomolov.ProjectiveMetricModel.lineAverage_compare_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.lineAverage_compare_scaled

/-- info: 'Bogomolov.metricOrbitEnd_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitEnd_sections

/-- info: 'Bogomolov.metricOrbitSplit_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitSplit_sections

/-- info: 'Bogomolov.metricJointBase_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricJointBase_sections

/-- info: 'Bogomolov.metricSquare_cutModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSquare_cutModel

/-- info: 'Bogomolov.ProjectiveMetricModel.orbit_cut_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.orbit_cut_model

/-- info: 'Bogomolov.ProjectiveMetricModel.square_cut_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.square_cut_model

/-- info: 'Bogomolov.metricMixedTest_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixedTest_continuous

/-- info: 'Bogomolov.metricMixedTest_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixedTest_periodic

/-- info: 'Bogomolov.metricTrace_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTrace_integrable

/-- info: 'Bogomolov.metricProjTrace_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricProjTrace_linear

/-- info: 'Bogomolov.metricProjTrace_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricProjTrace_smul

/-- info: 'Bogomolov.metricTrace_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTrace_weighted

/-- info: 'Bogomolov.metricCut_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCut_pencil

/-- info: 'Bogomolov.metricLineTarget_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLineTarget_cut

/-- info: 'Bogomolov.trace_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.trace_axis

/-- info: 'Bogomolov.axis_inner_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.axis_inner_apply

/-- info: 'Bogomolov.trace_axes_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.trace_axes_pair

/-- info: 'Bogomolov.moment_trace_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.moment_trace_gram

/-- info: 'Bogomolov.metricBlocks_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBlocks_apply

/-- info: 'Bogomolov.metricBlocks_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBlocks_inner

/-- info: 'Bogomolov.metricBlocks_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBlocks_mul

/-- info: 'Bogomolov.metricBlocks_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBlocks_pair

/-- info: 'Bogomolov.metricBlocks_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBlocks_eq

/-- info: 'Bogomolov.metricBlocks_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBlocks_trace

/-- info: 'Bogomolov.metricMixed_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixed_blocks

/-- info: 'Bogomolov.metricMixed_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixed_linear

/-- info: 'Bogomolov.metricTrace_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTrace_reverse

/-- info: 'Bogomolov.metricTrace_reverse_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTrace_reverse_pair

/-- info: 'Bogomolov.momentAxis_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.momentAxis_limit

/-- info: 'Bogomolov.momentBand_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.momentBand_limit

/-- info: 'Bogomolov.metricCell_real_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCell_real_volume

/-- info: 'Bogomolov.orbitTrace_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.orbitTrace_total

/-- info: 'Bogomolov.orbitCut_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.orbitCut_degree

/-- info: 'Bogomolov.orbitCutMass_of_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.orbitCutMass_of_volume

/-- info: 'Bogomolov.place_surface_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.place_surface_rows

/-- info: 'Bogomolov.geo_finite_tolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_finite_tolerance

/-- info: 'Bogomolov.geoRank_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoRank_control

/-- info: 'Bogomolov.geo_control_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_control_dense

/-- info: 'Bogomolov.metricGram_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGram_symmetric

/-- info: 'Bogomolov.metricPadded_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPadded_symmetric

/-- info: 'Bogomolov.metricSigned_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSigned_symmetric

/-- info: 'Bogomolov.metricPairProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPairProjection

/-- info: 'Bogomolov.metricPairProjection_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPairProjection_compress

/-- info: 'Bogomolov.metricLinePlane_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLinePlane_frame

/-- info: 'Bogomolov.metricPadded_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPadded_complex

/-- info: 'Bogomolov.metricLinePlane_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLinePlane_ae

/-- info: 'Bogomolov.momentTest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.momentTest_eq

/-- info: 'Bogomolov.WeightLimits.pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.WeightLimits.pad

/-- info: 'Bogomolov.orbitFamily_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.orbitFamily_split

/-- info: 'Bogomolov.signedCut_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signedCut_curve

/-- info: 'Bogomolov.signedCut_polarization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signedCut_polarization

/-- info: 'Bogomolov.geo_log_squared_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_log_squared_bounds

/-- info: 'Bogomolov.geo_cell_mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cell_mass_pos

/-- info: 'Bogomolov.geo_cut_quality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cut_quality

/-- info: 'Bogomolov.geo_cut_tolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_cut_tolerance

/-- info: 'Bogomolov.metricHessian_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricHessian_apply

/-- info: 'Bogomolov.metricSquareWeight_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSquareWeight_hessian

/-- info: 'Bogomolov.metricSquareWeight_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricSquareWeight_blocks

/-- info: 'Bogomolov.metricTrace_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTrace_rankOne

/-- info: 'Bogomolov.metricTrace_pair_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTrace_pair_rankOne

/-- info: 'Bogomolov.momentTest_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.momentTest_limit

/-- info: 'Bogomolov.gram_perturb_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.gram_perturb_identity

/-- info: 'Bogomolov.signedCut_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.signedCut_scalar

/-- info: 'Bogomolov.placeSample_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.placeSample_trace

/-- info: 'Bogomolov.geoConjugateLoci_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geoConjugateLoci_finite

/-- info: 'Bogomolov.geo_above_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_above_eventually

/-- info: 'Bogomolov.ArithPowerCut.dims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithPowerCut.dims

/-- info: 'Bogomolov.ArithPowerCut.flag_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ArithPowerCut.flag_one

/-- info: 'Bogomolov.metricMixed_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixed_line

/-- info: 'Bogomolov.metricMixed_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixed_hessian

/-- info: 'Bogomolov.metricMixed_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixed_point

/-- info: 'Bogomolov.TorusSample.moment_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.moment_integrable

/-- info: 'Bogomolov.TorusSample.moment_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.moment_inner

/-- info: 'Bogomolov.TorusSample.moment_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.moment_symmetric

/-- info: 'Bogomolov.TorusSample.moment_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.moment_entry

/-- info: 'Bogomolov.geo_select_of_power_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_select_of_power_bounds

/-- info: 'Bogomolov.metricProb_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricProb_integrable

/-- info: 'Bogomolov.metricPlane_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPlane_integrable

/-- info: 'Bogomolov.metricProjection_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricProjection_integrable

/-- info: 'Bogomolov.metricLaplacian_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLaplacian_integrable

/-- info: 'Bogomolov.metricGradient_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGradient_integrable

/-- info: 'Bogomolov.metricGradient_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricGradient_zero

/-- info: 'Bogomolov.TorusSample.moment_laplace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.moment_laplace

/-- info: 'Bogomolov.geo_tolerance_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_tolerance_selection

/-- info: 'Bogomolov.metricTraceForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricTraceForm_apply

/-- info: 'Bogomolov.metricCrossForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCrossForm_apply

/-- info: 'Bogomolov.metricInnerForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricInnerForm_apply

/-- info: 'Bogomolov.metricBilinear_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricBilinear_integrable

/-- info: 'Bogomolov.metricProductKernel_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricProductKernel_integral

/-- info: 'Bogomolov.metricMean_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMean_sample

/-- info: 'Bogomolov.metricProjection_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricProjection_sample

/-- info: 'Bogomolov.metricLaplacian_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricLaplacian_sample

/-- info: 'Bogomolov.arith_square_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_square_surface

/-- info: 'Bogomolov.arith_selected_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_selected_power

/-- info: 'Bogomolov.arith_select_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_select_square

/-- info: 'Bogomolov.geo_segre_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_segre_proper

/-- info: 'Bogomolov.geo_orbit_select_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_orbit_select_level

/-- info: 'Bogomolov.geo_square_select_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_square_select_level

/-- info: 'Bogomolov.metricCurve_product_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCurve_product_probability

/-- info: 'Bogomolov.metricMixed_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixed_probability

/-- info: 'Bogomolov.metricMixed_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixed_moment

/-- info: 'Bogomolov.TorusSample.linearMoment_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.linearMoment_lower

/-- info: 'Bogomolov.TorusSample.momentAxis_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.momentAxis_sq

/-- info: 'Bogomolov.TorusSample.energyMoment_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.TorusSample.energyMoment_bounds

/-- info: 'Bogomolov.geo_orbit_degree_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_orbit_degree_one

/-- info: 'Bogomolov.geo_orbit_power_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_orbit_power_cut

/-- info: 'Bogomolov.arith_moment_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.arith_moment_cut

/-- info: 'Bogomolov.cut_trace_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cut_trace_blocks

/-- info: 'Bogomolov.cut_integral_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cut_integral_pair

/-- info: 'Bogomolov.cut_projection_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cut_projection_mean

/-- info: 'Bogomolov.cut_square_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.cut_square_trace

/-- info: 'Bogomolov.metricOrbitTests_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitTests_continuous

/-- info: 'Bogomolov.metricOrbitTests_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitTests_periodic

/-- info: 'Bogomolov.ProjectiveMetricModel.metric_orbit_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.metric_orbit_tests

/-- info: 'Bogomolov.ProjectiveMetricModel.metric_mixed_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.ProjectiveMetricModel.metric_mixed_tests

/-- info: 'Bogomolov.momentPolynomial_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.momentPolynomial_mean

/-- info: 'Bogomolov.momentPolynomial_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.momentPolynomial_bound

/-- info: 'Bogomolov.momentPolynomial_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.momentPolynomial_cov

/-- info: 'Bogomolov.geo_normalized_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_normalized_join

/-- info: 'Bogomolov.geo_orbit_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_orbit_join

/-- info: 'Bogomolov.metricOrbitMatrix_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitMatrix_continuous

/-- info: 'Bogomolov.metricOrbitMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitMatrix_eq

/-- info: 'Bogomolov.metricOrbitForm_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitForm_continuous

/-- info: 'Bogomolov.moment_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.moment_covariance

/-- info: 'Bogomolov.metricOrbitValues_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitValues_prob

/-- info: 'Bogomolov.metricProjection_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricProjection_trace

/-- info: 'Bogomolov.metricOrbitValues_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitValues_mean

/-- info: 'Bogomolov.metricOrbitValues_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitValues_laplacian

/-- info: 'Bogomolov.metricProjection_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricProjection_entry

/-- info: 'Bogomolov.metricOrbitValues_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitValues_matrix

/-- info: 'Bogomolov.metricOrbitValues_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitValues_form

/-- info: 'Bogomolov.metricOrbitValues_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricOrbitValues_curve

/-- info: 'Bogomolov.metricMomentForm_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMomentForm_close

/-- info: 'Bogomolov.metricMixedCost_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixedCost_nonneg

/-- info: 'Bogomolov.metricCutCost_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCutCost_nonneg

/-- info: 'Bogomolov.metricMixedWeight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixedWeight_bound

/-- info: 'Bogomolov.metricMixedWeight_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixedWeight_continuous

/-- info: 'Bogomolov.metricPlane_cell_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricPlane_cell_integrable

/-- info: 'Bogomolov.metricMixedWeight_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricMixedWeight_integrable

/-- info: 'Bogomolov.metricCut_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCut_small

/-- info: 'Bogomolov.GeoCutApprox.weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoCutApprox.weaken

/-- info: 'Bogomolov.GeoCutApprox.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoCutApprox.neg

/-- info: 'Bogomolov.GeoCutApprox.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.GeoCutApprox.add

/-- info: 'Bogomolov.MetricCutControlled.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCutControlled.neg

/-- info: 'Bogomolov.MetricCutControlled.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCutControlled.add

/-- info: 'Bogomolov.metricCutControlled_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCutControlled_zero

/-- info: 'Bogomolov.metricCutControlled_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCutControlled_sum

/-- info: 'Bogomolov.metricCutControlled_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCutControlled_uniform

/-- info: 'Bogomolov.metricCutControlled_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCutControlled_pos

/-- info: 'Bogomolov.metricCutControlled_trig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCutControlled_trig

/-- info: 'Bogomolov.metricCutControlled_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCutControlled_rank

/-- info: 'Bogomolov.MetricCutControlled.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.MetricCutControlled.congr

/-- info: 'Bogomolov.metricRank_polarization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricRank_polarization

/-- info: 'Bogomolov.metricCutControlled_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCutControlled_tensor

/-- info: 'Bogomolov.metricCutControlled_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCutControlled_all

/-- info: 'Bogomolov.metricCutTests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCutTests

/-- info: 'Bogomolov.metricCutControl_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metricCutControl_continuous

/-- info: 'Bogomolov.metric_orbit_select_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_orbit_select_level

/-- info: 'Bogomolov.metric_square_select_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.metric_square_select_level

/-- info: 'Bogomolov.geo_select_orbit_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_select_orbit_cost

/-- info: 'Bogomolov.geo_select_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_select_orbit

/-- info: 'Bogomolov.geo_select_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bogomolov.geo_select_square

