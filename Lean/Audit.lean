import EffectiveSubspaceAndRoth

-- Stage 1: Lattice geometry and price of turning a short plane
#print axioms EffectiveSubspaceAndRoth.quotient_distance_lower_bound
#print axioms EffectiveSubspaceAndRoth.turning_price_lower_bound
#print axioms EffectiveSubspaceAndRoth.unimodular_2d_area_identity

-- Stage 2: Dyadic and p-adic scaling, clipping, covolume, and pigeonhole gap extraction
#print axioms EffectiveSubspaceAndRoth.exists_base_scale
#print axioms EffectiveSubspaceAndRoth.scale_log_height_bound
#print axioms EffectiveSubspaceAndRoth.clipped_prod_le
#print axioms EffectiveSubspaceAndRoth.scaling_covolume_lower_bound
#print axioms EffectiveSubspaceAndRoth.hadamard_last_minimum
#print axioms EffectiveSubspaceAndRoth.pigeonhole_gap_extraction

-- Stage 3: Strong Noetherian dimension descent and effective Subspace theorem
#print axioms EffectiveSubspaceAndRoth.relative_gap_theorem
#print axioms EffectiveSubspaceAndRoth.effective_subspace_theorem

-- Stage 4: Effective uniform Roth theorem
#print axioms EffectiveSubspaceAndRoth.roth_forms_product
#print axioms EffectiveSubspaceAndRoth.roth_coord_le_sq
#print axioms EffectiveSubspaceAndRoth.primitive_line_height_ge_log_q
#print axioms EffectiveSubspaceAndRoth.effective_uniform_roth
#print axioms EffectiveSubspaceAndRoth.effective_roth_denominator_bound
