import PoissonAuxiliary
import PaperIVEndpointAuditTools

#check @PoissonRoute.odd_exact_rounding_exponential
#check @PoissonRoute.UnrestrictedAdmitsMass
#check @PoissonRoute.unrestricted_mass_le_rank
#check @PoissonRoute.deterministic_matching_poisson
#check @PoissonRoute.unrestricted_mass_attains_rank
#check @PoissonRoute.unrestricted_mass_isGreatest
#check @PoissonRoute.rescaled_upper_identity
#check @PoissonRoute.rescaled_common_mean_upper_tendsto
#check @PoissonRoute.observed_inclusionMass
#check @PoissonRoute.k5_two_edge_inclusions
#check @PoissonRoute.k5_two_edge_transform
#check @PoissonRoute.k5First
#check @PoissonRoute.k5Second
#check @PoissonRoute.k5ObservedEdges
#check @PoissonRoute.k5_hit_polynomial_positive
#check @PoissonRoute.k5_hit_complex_roots
#check @PoissonRoute.k5_positive_covariance_nonreal_hit_example

set_option pp.all true
set_option pp.universes true
set_option pp.proofs true

audit_endpoint PoissonRoute.odd_exact_rounding_exponential
audit_endpoint PoissonRoute.UnrestrictedAdmitsMass
audit_endpoint PoissonRoute.unrestricted_mass_le_rank
audit_endpoint PoissonRoute.deterministic_matching_poisson
audit_endpoint PoissonRoute.unrestricted_mass_attains_rank
audit_endpoint PoissonRoute.unrestricted_mass_isGreatest
audit_endpoint PoissonRoute.rescaled_upper_identity
audit_endpoint PoissonRoute.rescaled_common_mean_upper_tendsto
audit_endpoint PoissonRoute.observed_inclusionMass
audit_endpoint PoissonRoute.k5_two_edge_inclusions
audit_endpoint PoissonRoute.k5_two_edge_transform
audit_endpoint PoissonRoute.k5First
audit_endpoint PoissonRoute.k5Second
audit_endpoint PoissonRoute.k5ObservedEdges
audit_endpoint PoissonRoute.k5_hit_polynomial_positive
audit_endpoint PoissonRoute.k5_hit_complex_roots
audit_endpoint PoissonRoute.k5_positive_covariance_nonreal_hit_example

example (r : ℕ) :
    IsGreatest {m : ℝ | PoissonRoute.UnrestrictedAdmitsMass r m} (r : ℝ) :=
  PoissonRoute.unrestricted_mass_isGreatest r
