import SchemeBridge.BiChart
import SchemeBridge.Weil
import SchemeBridge.RestrictDegree
import SchemeBridge.GenericTensor
import SchemeBridge.Points
import SchemeBridge.BiFiber
import SchemeBridge.GenericChart
import SchemeBridge.Subvariety
import SchemeBridge.BiPicard
import SchemeBridge.BiValues
import SchemeBridge.PointFrame
import SchemeBridge.GenericCut
import SchemeBridge.Dimension
import SchemeBridge.GlobalSections
import SchemeBridge.GeneralSection
import SchemeBridge.Cycles
import SchemeBridge.DiagonalSeries
import SchemeBridge.SliceMeasurable
import SchemeBridge.Coordinates
import SchemeBridge.Polarization
import SchemeBridge.SliceCount
import SchemeBridge.Embedding
import SchemeBridge.Cube
import SchemeBridge.DimIntrinsic
import SchemeBridge.ProductCycle
import SchemeBridge.AvoidExtra
import SchemeBridge.CoordHeight
import SchemeBridge.Degree
import SchemeBridge.ChernCycle
import SchemeBridge.PatchIncidence
import SchemeBridge.BiEmbedding
import SchemeBridge.CoordinateDegree
import SchemeBridge.MeanCycle
import SchemeBridge.DegreeAtlas
import SchemeBridge.MetricDegree
import SchemeBridge.BiSquare
import SchemeBridge.CycleDivisor
import SchemeBridge.MetricCycle
import SchemeBridge.BiKummer
import SchemeBridge.MeanDivisor
import SchemeBridge.ArchimedeanLift
import SchemeBridge.MetricFamily
import SchemeBridge.MetricGauge
import SchemeBridge.MetricTrace
import SchemeBridge.SurfaceDegree
import SchemeBridge.DiagonalMap
import SchemeBridge.PolarizedEmbedding
import SchemeBridge.WeilSum
import SchemeBridge.MetricFamilyHeight
import SchemeBridge.CommonMean
import SchemeBridge.CutVolumes
import SchemeBridge.DiagonalHilbert
import SchemeBridge.HeightClass
import SchemeBridge.SymmetricPicard
import SchemeBridge.ArithMean
import SchemeBridge.PointBands
import SchemeBridge.CutDegree
import SchemeBridge.DiagonalPower
import SchemeBridge.HeightPolar
import SchemeBridge.MeanBundle
import SchemeBridge.SpectralLift
import SchemeBridge.CutMass
import SchemeBridge.DegreeEquality
import SchemeBridge.NeronTate
import SchemeBridge.PowerBundle
import SchemeBridge.SpectralDegree
import SchemeBridge.Statement
import SchemeBridge.ClassComparison
import SchemeBridge.SpectralPair
import SchemeBridge.HeightEquality
import SchemeBridge.SpectralApproximation
import SchemeBridge.ArithWeighted
import SchemeBridge.HorizontalIndex
import SchemeBridge.Realization
import SchemeBridge.SurfaceFive
import SchemeBridge.RealizationGeometry
import SchemeBridge.ArithLine
import SchemeBridge.Obstruction
import SchemeBridge.ArithUniform
import SchemeBridge.ArithmeticReduction
import SchemeBridge.PicardRepresentative
import SchemeBridge.LocalMoment
import SchemeBridge.ArithMoment
import SchemeBridge.SpectralMoment
import SchemeBridge.SliceReduction
import SchemeBridge.ArithSlices
import SchemeBridge.Main
import SchemeBridge.ProjectiveConclusion
import SchemeBridge.EquivalentForms

/-- info: 'SchemeBridge.exists_pair_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.exists_pair_chart

/-- info: 'SchemeBridge.pointEval_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointEval_res

/-- info: 'SchemeBridge.pointEval_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointEval_app

/-- info: 'SchemeBridge.pointEval_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointEval_ratio

/-- info: 'SchemeBridge.pointEval_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointEval_top

/-- info: 'SchemeBridge.pointEval_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointEval_coeff

/-- info: 'SchemeBridge.chartScalar_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.chartScalar_section

/-- info: 'SchemeBridge.chartScalar_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.chartScalar_eval

/-- info: 'SchemeBridge.weilHeight_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.weilHeight_mk

/-- info: 'SchemeBridge.weilHeight_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.weilHeight_rep

/-- info: 'SchemeBridge.canonical_from_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.canonical_from_embedding

/-- info: 'SchemeBridge.canonical_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.canonical_unique

/-- info: 'SchemeBridge.restrict_ample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.restrict_ample

/-- info: 'SchemeBridge.degree_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.degree_restrict

/-- info: 'SchemeBridge.reduced_generic_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.reduced_generic_tensor

/-- info: 'SchemeBridge.reduced_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.reduced_factor

/-- info: 'SchemeBridge.reduced_specialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.reduced_specialization

/-- info: 'SchemeBridge.atPoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.atPoint_injective

/-- info: 'SchemeBridge.atPoint_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.atPoint_range

/-- info: 'SchemeBridge.atPoint_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.atPoint_dense

/-- info: 'SchemeBridge.dense_on_scheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.dense_on_scheme

/-- info: 'SchemeBridge.recover_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.recover_closed

/-- info: 'SchemeBridge.preimage_reflects_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.preimage_reflects_inclusion

/-- info: 'SchemeBridge.point_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.point_irreducible

/-- info: 'SchemeBridge.ambient_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ambient_irreducible

/-- info: 'SchemeBridge.exists_unit_between_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.exists_unit_between_frames

/-- info: 'SchemeBridge.transport_chart_scalars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.transport_chart_scalars

/-- info: 'SchemeBridge.agree_overField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.agree_overField

/-- info: 'SchemeBridge.generic_chart_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.generic_chart_factor

/-- info: 'SchemeBridge.generic_chart_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.generic_chart_power

/-- info: 'SchemeBridge.integral_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.integral_support

/-- info: 'SchemeBridge.subvar_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.subvar_ext

/-- info: 'SchemeBridge.subvar_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.subvar_of_closed

/-- info: 'SchemeBridge.pointsOn_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointsOn_irreducible

/-- info: 'SchemeBridge.pointsOn_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointsOn_closed

/-- info: 'SchemeBridge.pointsOn_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointsOn_subset

/-- info: 'SchemeBridge.pointsOn_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointsOn_injective

/-- info: 'SchemeBridge.pointsOn_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointsOn_surjective

/-- info: 'SchemeBridge.dense_on_subvar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.dense_on_subvar

/-- info: 'SchemeBridge.bundlePic_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.bundlePic_iso

/-- info: 'SchemeBridge.bundlePic_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.bundlePic_tensor

/-- info: 'SchemeBridge.bundlePic_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.bundlePic_pull

/-- info: 'SchemeBridge.twistPic_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.twistPic_add

/-- info: 'SchemeBridge.twistPic_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.twistPic_nat

/-- info: 'SchemeBridge.pullPic_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pullPic_comp

/-- info: 'SchemeBridge.pairBundle_pic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pairBundle_pic

/-- info: 'SchemeBridge.represents.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.represents.integral

/-- info: 'SchemeBridge.represents.chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.represents.chart

/-- info: 'SchemeBridge.biValue_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.biValue_transport

/-- info: 'SchemeBridge.pointEval_detect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointEval_detect

/-- info: 'SchemeBridge.PointFrame.eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.PointFrame.eq_smul

/-- info: 'SchemeBridge.PointFrame.value_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.PointFrame.value_of_smul

/-- info: 'SchemeBridge.PointFrame.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.PointFrame.change

/-- info: 'SchemeBridge.PointFrame.detect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.PointFrame.detect

/-- info: 'SchemeBridge.locus_radical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.locus_radical

/-- info: 'SchemeBridge.hyperForm_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.hyperForm_degree

/-- info: 'SchemeBridge.hyperForm_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.hyperForm_eval

/-- info: 'SchemeBridge.slice_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.slice_closed

/-- info: 'SchemeBridge.hyperForm_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.hyperForm_local

/-- info: 'SchemeBridge.slice_radical_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.slice_radical_mem

/-- info: 'SchemeBridge.generic_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.generic_saturation

/-- info: 'SchemeBridge.krull_closed_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.krull_closed_points

/-- info: 'SchemeBridge.ambient_krull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ambient_krull

/-- info: 'SchemeBridge.onSubscheme_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.onSubscheme_range

/-- info: 'SchemeBridge.subvar_krull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.subvar_krull

/-- info: 'SchemeBridge.coordinate_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coordinate_dimension

/-- info: 'SchemeBridge.ambient_coordinate_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ambient_coordinate_dimension

/-- info: 'SchemeBridge.PointFrame.value_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.PointFrame.value_add

/-- info: 'SchemeBridge.PointFrame.value_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.PointFrame.value_smul

/-- info: 'SchemeBridge.small_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.small_generators

/-- info: 'SchemeBridge.ae_independentChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ae_independentChart

/-- info: 'SchemeBridge.ae_hyper_notzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ae_hyper_notzero

/-- info: 'SchemeBridge.ae_hyper_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ae_hyper_regular

/-- info: 'SchemeBridge.ae_slice_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ae_slice_difference

/-- info: 'SchemeBridge.ae_slice_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ae_slice_degree

/-- info: 'SchemeBridge.pointsOn_proper_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointsOn_proper_iff

/-- info: 'SchemeBridge.pointsOn_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointsOn_integral

/-- info: 'SchemeBridge.scheme_transverse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.scheme_transverse_iff

/-- info: 'SchemeBridge.scheme_minimum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.scheme_minimum_eq

/-- info: 'SchemeBridge.scheme_difference_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.scheme_difference_dense

/-- info: 'SchemeBridge.biValue_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.biValue_frame

/-- info: 'SchemeBridge.scaled_section_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.scaled_section_injective

/-- info: 'SchemeBridge.diagonal_biSection_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.diagonal_biSection_dimension

/-- info: 'SchemeBridge.distinctLines_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.distinctLines_of_sep

/-- info: 'SchemeBridge.distinctLines_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.distinctLines_open

/-- info: 'SchemeBridge.sampleCone_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.sampleCone_closed

/-- info: 'SchemeBridge.incidence_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.incidence_closed

/-- info: 'SchemeBridge.tuple_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.tuple_open

/-- info: 'SchemeBridge.incidence_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.incidence_measurable

/-- info: 'SchemeBridge.measurable_multiSlice_embeddings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.measurable_multiSlice_embeddings

/-- info: 'SchemeBridge.has_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.has_coordinates

/-- info: 'SchemeBridge.coords_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coords_nonzero

/-- info: 'SchemeBridge.reads_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.reads_coords

/-- info: 'SchemeBridge.coords_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coords_closed

/-- info: 'SchemeBridge.coords_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coords_topology

/-- info: 'SchemeBridge.coords_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coords_separate

/-- info: 'SchemeBridge.coords_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coords_integral

/-- info: 'SchemeBridge.coords_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coords_dimension

/-- info: 'SchemeBridge.coords_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coords_ambient

/-- info: 'SchemeBridge.Polarization.pullback_pic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.pullback_pic

/-- info: 'SchemeBridge.Polarization.even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.even

/-- info: 'SchemeBridge.Polarization.squared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.squared

/-- info: 'SchemeBridge.Polarization.squared_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.squared_iso

/-- info: 'SchemeBridge.exact_card_by_embeddings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.exact_card_by_embeddings

/-- info: 'SchemeBridge.measurable_multiSlice_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.measurable_multiSlice_count

/-- info: 'SchemeBridge.multiSlice_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.multiSlice_succ

/-- info: 'SchemeBridge.ae_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ae_cons

/-- info: 'SchemeBridge.finite_has_dim_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.finite_has_dim_zero

/-- info: 'SchemeBridge.ae_slice_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ae_slice_count

/-- info: 'SchemeBridge.toProj_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.toProj_over

/-- info: 'SchemeBridge.coord_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_nonzero

/-- info: 'SchemeBridge.coord_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_closed

/-- info: 'SchemeBridge.coord_topology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_topology

/-- info: 'SchemeBridge.coord_separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_separate

/-- info: 'SchemeBridge.coord_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_read

/-- info: 'SchemeBridge.coord_subdim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_subdim

/-- info: 'SchemeBridge.coord_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_dim

/-- info: 'SchemeBridge.coord_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_points

/-- info: 'SchemeBridge.coord_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_transverse

/-- info: 'SchemeBridge.Polarization.pullback_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.pullback_multiple

/-- info: 'SchemeBridge.Polarization.pullback_multiple_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.pullback_multiple_iso

/-- info: 'SchemeBridge.Polarization.pullback_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.pullback_unit

/-- info: 'SchemeBridge.Polarization.pullback_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.pullback_negative

/-- info: 'SchemeBridge.Polarization.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.square

/-- info: 'SchemeBridge.dim_of_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.dim_of_equal

/-- info: 'SchemeBridge.dim_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.dim_cast

/-- info: 'SchemeBridge.delta_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.delta_dimension

/-- info: 'SchemeBridge.abelian_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.abelian_integral

/-- info: 'SchemeBridge.dim_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.dim_ambient

/-- info: 'SchemeBridge.dim_subscheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.dim_subscheme

/-- info: 'SchemeBridge.pushed_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pushed_dimension

/-- info: 'SchemeBridge.pushed_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pushed_coeff

/-- info: 'SchemeBridge.pushed_coeff_of_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pushed_coeff_of_dimension

/-- info: 'SchemeBridge.ae_slice_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ae_slice_finite

/-- info: 'SchemeBridge.ae_more_sections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ae_more_sections

/-- info: 'SchemeBridge.ae_slice_on_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ae_slice_on_open

/-- info: 'SchemeBridge.generic_degree_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.generic_degree_integral

/-- info: 'SchemeBridge.generic_degree_on_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.generic_degree_on_open

/-- info: 'SchemeBridge.coord_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_point

/-- info: 'SchemeBridge.coord_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_height

/-- info: 'SchemeBridge.Polarization.volume_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.volume_eq

/-- info: 'SchemeBridge.Polarization.degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.degree_eq

/-- info: 'SchemeBridge.cutCycle_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.cutCycle_class

/-- info: 'SchemeBridge.crossCycle_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.crossCycle_apply

/-- info: 'SchemeBridge.incidence_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.incidence_affine

/-- info: 'SchemeBridge.encard_union_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.encard_union_maps

/-- info: 'SchemeBridge.patches_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.patches_equation

/-- info: 'SchemeBridge.patches_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.patches_counts

/-- info: 'SchemeBridge.fsArea_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.fsArea_degree

/-- info: 'SchemeBridge.fsArea_degree_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.fsArea_degree_real

/-- info: 'SchemeBridge.pairMap_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pairMap_fst

/-- info: 'SchemeBridge.pairMap_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pairMap_snd

/-- info: 'SchemeBridge.inputPair_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.inputPair_closed

/-- info: 'SchemeBridge.coord_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_represents

/-- info: 'SchemeBridge.pairMap_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pairMap_represents

/-- info: 'SchemeBridge.inputPair_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.inputPair_represents

/-- info: 'SchemeBridge.outputPair_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.outputPair_represents

/-- info: 'SchemeBridge.has_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.has_embedding

/-- info: 'SchemeBridge.dim_lt_of_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.dim_lt_of_proper

/-- info: 'SchemeBridge.obstruction_eq_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.obstruction_eq_coord

/-- info: 'SchemeBridge.minimum_eq_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.minimum_eq_coord

/-- info: 'SchemeBridge.bound_iff_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.bound_iff_coord

/-- info: 'SchemeBridge.pushedCycle_codimOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pushedCycle_codimOne

/-- info: 'SchemeBridge.starting_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.starting_dimension

/-- info: 'SchemeBridge.degree_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.degree_normalization

/-- info: 'SchemeBridge.clear_mean_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.clear_mean_denominator

/-- info: 'SchemeBridge.degree_by_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.degree_by_atlas

/-- info: 'SchemeBridge.exists_degree_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.exists_degree_atlas

/-- info: 'SchemeBridge.metric_degree_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_degree_formula

/-- info: 'SchemeBridge.metric_period_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_period_degree

/-- info: 'SchemeBridge.metric_arch_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_arch_degree

/-- info: 'SchemeBridge.embeddingClass_pic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.embeddingClass_pic

/-- info: 'SchemeBridge.mapPic_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.mapPic_multiple

/-- info: 'SchemeBridge.pairPic_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pairPic_multiple

/-- info: 'SchemeBridge.polarized_pair_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.polarized_pair_iso

/-- info: 'SchemeBridge.cycles_in_codim_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.cycles_in_codim_one

/-- info: 'SchemeBridge.cycleDivisor_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.cycleDivisor_apply

/-- info: 'SchemeBridge.cycleDivisor_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.cycleDivisor_value

/-- info: 'SchemeBridge.rationalDivisor_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.rationalDivisor_tmul

/-- info: 'SchemeBridge.metric_cycle_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_cycle_degree

/-- info: 'SchemeBridge.metric_cycle_real_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_cycle_real_degree

/-- info: 'SchemeBridge.metric_extension_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_extension_degree

/-- info: 'SchemeBridge.metric_arch_cycle_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_arch_cycle_degree

/-- info: 'SchemeBridge.eventually_biSection_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.eventually_biSection_surjective

/-- info: 'SchemeBridge.exists_polarized_veronese' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.exists_polarized_veronese

/-- info: 'SchemeBridge.abelian_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.abelian_smooth

/-- info: 'SchemeBridge.abelian_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.abelian_regular

/-- info: 'SchemeBridge.abelian_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.abelian_factorial

/-- info: 'SchemeBridge.abelian_noetherian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.abelian_noetherian

/-- info: 'SchemeBridge.mixedDivisor_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.mixedDivisor_coeff

/-- info: 'SchemeBridge.meanDivisor_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.meanDivisor_formula

/-- info: 'SchemeBridge.meanDivisor_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.meanDivisor_cycle

/-- info: 'SchemeBridge.archimedean_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.archimedean_bound

/-- info: 'SchemeBridge.metric_family_complex_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_family_complex_degree

/-- info: 'SchemeBridge.metric_family_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_family_degree

/-- info: 'SchemeBridge.metric_family_first_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_family_first_degree

/-- info: 'SchemeBridge.metric_family_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_family_comparison

/-- info: 'SchemeBridge.metric_family_power_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_family_power_comparison

/-- info: 'SchemeBridge.metric_place_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_place_mass

/-- info: 'SchemeBridge.metric_place_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_place_variation

/-- info: 'SchemeBridge.metric_curve_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_curve_test

/-- info: 'SchemeBridge.metric_graph_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_graph_ambient

/-- info: 'SchemeBridge.metric_graph_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_graph_cycle

/-- info: 'SchemeBridge.metric_ambient_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_ambient_trace

/-- info: 'SchemeBridge.metric_weighted_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_weighted_trace

/-- info: 'SchemeBridge.metric_ambient_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_ambient_invariant

/-- info: 'SchemeBridge.metric_weighted_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_weighted_invariant

/-- info: 'SchemeBridge.surface_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.surface_degree

/-- info: 'SchemeBridge.diagonalMap_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.diagonalMap_fst

/-- info: 'SchemeBridge.diagonalMap_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.diagonalMap_snd

/-- info: 'SchemeBridge.diagonalMap_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.diagonalMap_closed

/-- info: 'SchemeBridge.diagonalMap_pic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.diagonalMap_pic

/-- info: 'SchemeBridge.section_toAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.section_toAmbient

/-- info: 'SchemeBridge.point_toAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.point_toAmbient

/-- info: 'SchemeBridge.toAmbient_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.toAmbient_injective

/-- info: 'SchemeBridge.toAmbient_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.toAmbient_range

/-- info: 'SchemeBridge.pointsOfImmersion_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointsOfImmersion_ambient

/-- info: 'SchemeBridge.pointsOfImmersion_subscheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pointsOfImmersion_subscheme

/-- info: 'SchemeBridge.Polarization.exists_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.exists_embedding

/-- info: 'SchemeBridge.Polarization.exists_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.exists_model

/-- info: 'SchemeBridge.weil_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.weil_finite

/-- info: 'SchemeBridge.prime_terms_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.prime_terms_finite

/-- info: 'SchemeBridge.weilSum_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.weilSum_formula

/-- info: 'SchemeBridge.weilSum_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.weilSum_finset

/-- info: 'SchemeBridge.rationalWeilSum_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.rationalWeilSum_mean

/-- info: 'SchemeBridge.map_weilSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.map_weilSum

/-- info: 'SchemeBridge.metric_height_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_height_balance

/-- info: 'SchemeBridge.metric_height_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.metric_height_linear

/-- info: 'SchemeBridge.diagonal_eigenvectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.diagonal_eigenvectors

/-- info: 'SchemeBridge.common_algebraic_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.common_algebraic_mean

/-- info: 'SchemeBridge.common_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.common_charpoly

/-- info: 'SchemeBridge.common_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.common_spectrum

/-- info: 'SchemeBridge.common_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.common_diagonal

/-- info: 'SchemeBridge.common_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.common_frame

/-- info: 'SchemeBridge.bound_of_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.bound_of_covariance

/-- info: 'SchemeBridge.placeMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.placeMass

/-- info: 'SchemeBridge.orbitCutMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.orbitCutMass

/-- info: 'SchemeBridge.placeSquareMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.placeSquareMass

/-- info: 'SchemeBridge.diagonal_hilbert_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.diagonal_hilbert_rank

/-- info: 'SchemeBridge.globalModule_finrank_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.globalModule_finrank_congr

/-- info: 'SchemeBridge.rational_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.rational_multiple

/-- info: 'SchemeBridge.embeddingClass_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.embeddingClass_normalized

/-- info: 'SchemeBridge.sectionCanonical_asSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.sectionCanonical_asSection

/-- info: 'SchemeBridge.sectionCanonical_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.sectionCanonical_height

/-- info: 'SchemeBridge.repLine_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.repLine_class

/-- info: 'SchemeBridge.pullInv_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pullInv_twice

/-- info: 'SchemeBridge.invRat_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.invRat_tmul

/-- info: 'SchemeBridge.invRat_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.invRat_twice

/-- info: 'SchemeBridge.evenPart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.evenPart_apply

/-- info: 'SchemeBridge.evenPart_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.evenPart_even

/-- info: 'SchemeBridge.evenPart_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.evenPart_fixed

/-- info: 'SchemeBridge.evenPart_tmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.evenPart_tmul

/-- info: 'SchemeBridge.evenPart_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.evenPart_line

/-- info: 'SchemeBridge.even_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.even_sum

/-- info: 'SchemeBridge.pullInv_of_polarization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.pullInv_of_polarization

/-- info: 'SchemeBridge.orbit_flag_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.orbit_flag_mean

/-- info: 'SchemeBridge.orbit_flag_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.orbit_flag_frame

/-- info: 'SchemeBridge.orbit_flag_common_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.orbit_flag_common_mean

/-- info: 'SchemeBridge.point_functional_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.point_functional_bands

/-- info: 'SchemeBridge.spectral_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.spectral_height_bound

/-- info: 'SchemeBridge.place_surface_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.place_surface_degree

/-- info: 'SchemeBridge.squareCut_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.squareCut_degree

/-- info: 'SchemeBridge.bundlePic_power_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.bundlePic_power_iso

/-- info: 'SchemeBridge.diagonal_hilbert_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.diagonal_hilbert_power

/-- info: 'SchemeBridge.polar_height_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.polar_height_aux

/-- info: 'SchemeBridge.sectionCanonical_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.sectionCanonical_quadratic

/-- info: 'SchemeBridge.prime_cartier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.prime_cartier

/-- info: 'SchemeBridge.divisorBundle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.divisorBundle_eq

/-- info: 'SchemeBridge.meanBundle_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.meanBundle_even

/-- info: 'SchemeBridge.meanBundle_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.meanBundle_formula

/-- info: 'SchemeBridge.cycleBundle_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.cycleBundle_even

/-- info: 'SchemeBridge.cycleBundle_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.cycleBundle_mixed

/-- info: 'SchemeBridge.spectral_lift_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.spectral_lift_exists

/-- info: 'SchemeBridge.SpectralLift.dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralLift.dominated

/-- info: 'SchemeBridge.SpectralLift.point_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralLift.point_limit

/-- info: 'SchemeBridge.placeSquare_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.placeSquare_volume

/-- info: 'SchemeBridge.squareCutMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.squareCutMass

/-- info: 'SchemeBridge.coord_intrinsic_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_intrinsic_degree

/-- info: 'SchemeBridge.coord_volume_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_volume_eq

/-- info: 'SchemeBridge.coord_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_degree_eq

/-- info: 'SchemeBridge.abelian_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.abelian_projective

/-- info: 'SchemeBridge.Polarization.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.model

/-- info: 'SchemeBridge.sectionCanonical_neronTate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.sectionCanonical_neronTate

/-- info: 'SchemeBridge.Polarization.exists_neronTate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.exists_neronTate

/-- info: 'SchemeBridge.Polarization.height_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.height_spec

/-- info: 'SchemeBridge.power_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.power_zero

/-- info: 'SchemeBridge.power_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.power_step

/-- info: 'SchemeBridge.power_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.power_one

/-- info: 'SchemeBridge.power_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.power_even

/-- info: 'SchemeBridge.spectral_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.spectral_even

/-- info: 'SchemeBridge.spectral_complement_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.spectral_complement_even

/-- info: 'SchemeBridge.SpectralLift.degree_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralLift.degree_limit

/-- info: 'SchemeBridge.SpectralLift.degree_eventually_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralLift.degree_eventually_positive

/-- info: 'SchemeBridge.positive_codimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.positive_codimension

/-- info: 'SchemeBridge.dimension_at_least_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.dimension_at_least_two

/-- info: 'SchemeBridge.operator_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.operator_scale

/-- info: 'SchemeBridge.cycle_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.cycle_operator

/-- info: 'SchemeBridge.power_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.power_operator

/-- info: 'SchemeBridge.mean_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.mean_operator

/-- info: 'SchemeBridge.spectral_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.spectral_operator

/-- info: 'SchemeBridge.normalizedCorrection_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.normalizedCorrection_nonneg

/-- info: 'SchemeBridge.normalizedCorrection_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.normalizedCorrection_le

/-- info: 'SchemeBridge.spectral_pair_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.spectral_pair_exists

/-- info: 'SchemeBridge.SpectralPair.constant_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.constant_bound

/-- info: 'SchemeBridge.Polarization.height_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.height_unique

/-- info: 'SchemeBridge.coord_height_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_height_eq

/-- info: 'SchemeBridge.coord_minimum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.coord_minimum_eq

/-- info: 'SchemeBridge.spectral_approx_of_cycle_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.spectral_approx_of_cycle_formula

/-- info: 'SchemeBridge.normalizedCorrection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.normalizedCorrection_eq

/-- info: 'SchemeBridge.SpectralPair.mass_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.mass_gaps

/-- info: 'SchemeBridge.SpectralPair.weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.weighted_bound

/-- info: 'SchemeBridge.SpectralPair.weighted_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.weighted_limit

/-- info: 'SchemeBridge.arith_surface_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.arith_surface_transfer

/-- info: 'SchemeBridge.SpectralPair.slice_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.slice_limit

/-- info: 'SchemeBridge.SpectralPair.sizeFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.sizeFactor_pos

/-- info: 'SchemeBridge.SpectralPair.costScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.costScale_pos

/-- info: 'SchemeBridge.SpectralPair.horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.horizontal

/-- info: 'SchemeBridge.Polarization.realizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.realizable

/-- info: 'SchemeBridge.surface_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.surface_five

/-- info: 'SchemeBridge.surface_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.surface_degrees

/-- info: 'SchemeBridge.Realization.ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.ambient

/-- info: 'SchemeBridge.Realization.dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.dim

/-- info: 'SchemeBridge.Realization.proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.proper

/-- info: 'SchemeBridge.Realization.transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.transverse

/-- info: 'SchemeBridge.Realization.ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.ratio

/-- info: 'SchemeBridge.Realization.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.obstruction

/-- info: 'SchemeBridge.Realization.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.minimum

/-- info: 'SchemeBridge.Realization.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.bound

/-- info: 'SchemeBridge.Realization.degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.degree_bound

/-- info: 'SchemeBridge.line_tests_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.line_tests_over

/-- info: 'SchemeBridge.line_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.line_tests

/-- info: 'SchemeBridge.uniform_line_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.uniform_line_tests

/-- info: 'SchemeBridge.SpectralPair.line_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.line_limit

/-- info: 'SchemeBridge.closed_surface_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.closed_surface_degrees

/-- info: 'SchemeBridge.closed_square_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.closed_square_proper

/-- info: 'SchemeBridge.SpectralPair.closed_line_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.closed_line_limit

/-- info: 'SchemeBridge.Polarization.volume_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.volume_pos

/-- info: 'SchemeBridge.Polarization.degree_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.degree_pos

/-- info: 'SchemeBridge.Polarization.obstruction_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.obstruction_pos

/-- info: 'SchemeBridge.Polarization.obstruction_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.obstruction_attained

/-- info: 'SchemeBridge.Polarization.obstruction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.obstruction_le

/-- info: 'SchemeBridge.Polarization.height_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.height_nonneg

/-- info: 'SchemeBridge.Polarization.minimum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.minimum_nonneg

/-- info: 'SchemeBridge.paperV_degree_corollary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.paperV_degree_corollary

/-- info: 'SchemeBridge.SpectralPair.quotient_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.quotient_close

/-- info: 'SchemeBridge.SpectralPair.uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.uniform_bound

/-- info: 'SchemeBridge.Realization.bounds_at_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.bounds_at_levels

/-- info: 'SchemeBridge.Realization.arithmetic_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.arithmetic_reduction

/-- info: 'SchemeBridge.integral_tmul_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.integral_tmul_equal

/-- info: 'SchemeBridge.rational_tmul_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.rational_tmul_scale

/-- info: 'SchemeBridge.rational_tmul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.rational_tmul_eq

/-- info: 'SchemeBridge.rational_tmul_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.rational_tmul_denominator

/-- info: 'SchemeBridge.rational_tmul_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.rational_tmul_invariant

/-- info: 'SchemeBridge.rational_common_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.rational_common_multiple

/-- info: 'SchemeBridge.ample_iff_height_ample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ample_iff_height_ample

/-- info: 'SchemeBridge.ample_picard_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.ample_picard_power

/-- info: 'SchemeBridge.Polarization.rational_ample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.rational_ample

/-- info: 'SchemeBridge.polarization_of_rational_ample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.polarization_of_rational_ample

/-- info: 'SchemeBridge.polarization_rational_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.polarization_rational_iff

/-- info: 'SchemeBridge.Polarization.common_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.common_multiple

/-- info: 'SchemeBridge.Polarization.embedding_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.embedding_multiple

/-- info: 'SchemeBridge.Polarization.embedding_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.embedding_common

/-- info: 'SchemeBridge.Polarization.volume_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.volume_congr

/-- info: 'SchemeBridge.Polarization.degree_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.degree_congr

/-- info: 'SchemeBridge.Polarization.obstruction_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.obstruction_congr

/-- info: 'SchemeBridge.Polarization.height_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.height_congr

/-- info: 'SchemeBridge.Polarization.minimum_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.minimum_congr

/-- info: 'SchemeBridge.Polarization.bound_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.bound_congr

/-- info: 'SchemeBridge.Polarization.degree_bound_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.degree_bound_congr

/-- info: 'SchemeBridge.paperV_iff_rational_ample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.paperV_iff_rational_ample

/-- info: 'SchemeBridge.arith_locus_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.arith_locus_mass

/-- info: 'SchemeBridge.arith_orbit_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.arith_orbit_mass

/-- info: 'SchemeBridge.arith_orbit_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.arith_orbit_close

/-- info: 'SchemeBridge.SpectralPair.lineClose_of_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.lineClose_of_approx

/-- info: 'SchemeBridge.SpectralPair.curveEstimate_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.curveEstimate_radius

/-- info: 'SchemeBridge.SpectralPair.lineSlices_tolerances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.lineSlices_tolerances

/-- info: 'SchemeBridge.SpectralPair.localMoment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.localMoment_eq

/-- info: 'SchemeBridge.SpectralPair.localMoment_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.localMoment_limit

/-- info: 'SchemeBridge.SpectralPair.average_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.average_limit

/-- info: 'SchemeBridge.SpectralPair.moment_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.moment_bound

/-- info: 'SchemeBridge.covariance_from_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.covariance_from_slices

/-- info: 'SchemeBridge.SpectralPair.lineSlices_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.SpectralPair.lineSlices_exists

/-- info: 'SchemeBridge.covariance_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.covariance_unconditional

/-- info: 'SchemeBridge.effective_bogomolov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.effective_bogomolov

/-- info: 'SchemeBridge.paperV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.paperV

/-- info: 'SchemeBridge.paperV_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.paperV_explicit

/-- info: 'SchemeBridge.paperV_Qbar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.paperV_Qbar

/-- info: 'SchemeBridge.projective_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.projective_both

/-- info: 'SchemeBridge.effective_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.effective_projective

/-- info: 'SchemeBridge.paperV_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.paperV_rational

/-- info: 'SchemeBridge.Realization.thresholdSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Realization.thresholdSet

/-- info: 'SchemeBridge.Polarization.minimum_isGLB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.minimum_isGLB

/-- info: 'SchemeBridge.Polarization.obstruction_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.Polarization.obstruction_isLeast

/-- info: 'SchemeBridge.paperV_dense_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.paperV_dense_threshold

/-- info: 'SchemeBridge.paperV_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SchemeBridge.paperV_height

