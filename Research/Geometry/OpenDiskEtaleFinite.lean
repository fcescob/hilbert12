import Research.Geometry.OpenDiskEtale
import Research.Geometry.OpenDiskFinite

namespace TorsionFields.Geometry.OpenDisk

open IsLocalRing Rigidity.InverseSpectrum

/-- On a complete ordinary disk, finite freeness supplies both hypotheses of
the horizontal Jacobian criterion. -/
theorem etaleAt_origin {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    {J : Type} [Fintype J] (D : OpenDisk p O J) : EtaleAt D.f (origin O J) :=
  D.f_etaleAt D.f_finite D.f_flat

#print axioms etaleAt_origin

end TorsionFields.Geometry.OpenDisk
