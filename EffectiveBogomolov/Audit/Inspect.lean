import EffectiveBogomolov

/-! Review the statement, data and permitted axioms independently of
the all-module declaration registry. -/

open SchemeBridge
#print AlgebraicGeometry.IsAbelianVariety
#print SchemeBridge.Points
#print SchemeBridge.asSection
#print SchemeBridge.atPoint
#print SchemeBridge.dim
#print SchemeBridge.proper
#print SchemeBridge.containedIn
#print Faltings.IsAmpleClass
#print Faltings.IsEvenClass
#print SchemeBridge.Polarization
#print SchemeBridge.Subvar
#print SchemeBridge.schemeTransverse
#print SchemeBridge.Polarization.height
#print Faltings.IsNeronTateHeight
#print SchemeBridge.schemeMinimum
#print SchemeBridge.Polarization.volume
#print SchemeBridge.Polarization.degree
#print SchemeBridge.Polarization.degreeAt
#print SchemeBridge.Polarization.obstructionRatio
#print SchemeBridge.Obstructions
#print SchemeBridge.Polarization.obstruction
#print Bogomolov.ratio
#print Bogomolov.baseConstant
#print SchemeBridge.PaperVBound
#print SchemeBridge.PaperVDegreeBound
#print SchemeBridge.PaperV
#print Bogomolov.EffectiveBogomolov
#check @SchemeBridge.polarization_rational_iff
#check @SchemeBridge.Polarization.height_congr
#check @SchemeBridge.Polarization.degree_congr
#check @SchemeBridge.covariance_unconditional
#check @SchemeBridge.Polarization.height_spec
#check @SchemeBridge.Polarization.obstruction_attained
#check @SchemeBridge.effective_bogomolov
#check @SchemeBridge.paperV
#check @SchemeBridge.paperV_explicit
#check @SchemeBridge.paperV_Qbar

#print axioms Bogomolov.geo_select_orbit
#print axioms Bogomolov.geo_select_square
#print axioms SchemeBridge.orbitCutMass
#print axioms SchemeBridge.squareCutMass
#print axioms SchemeBridge.covariance_unconditional
#print axioms SchemeBridge.effective_bogomolov
#print axioms SchemeBridge.paperV
#print axioms SchemeBridge.paperV_explicit
#print axioms SchemeBridge.paperV_Qbar
#check @SchemeBridge.effective_projective
#check @SchemeBridge.paperV_rational
#check @SchemeBridge.Polarization.minimum_isGLB
#check @SchemeBridge.Polarization.obstruction_isLeast
#check @SchemeBridge.paperV_dense_threshold
#check @SchemeBridge.paperV_height
#print axioms SchemeBridge.effective_projective
#print axioms SchemeBridge.paperV_rational
#print axioms SchemeBridge.Polarization.minimum_isGLB
#print axioms SchemeBridge.Polarization.obstruction_isLeast
#print axioms SchemeBridge.paperV_dense_threshold
#print axioms SchemeBridge.paperV_height

