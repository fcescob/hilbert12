import Lib.Shimura.AbelianScheme.GlobalCMScalarIsogeny
import Lib.Shimura.AbelianScheme.CMGeometricDivision

/-! Faithfulness of the order on the scheme-theoretic special-fibre kernel of [p]. -/

noncomputable section
open AlgebraicGeometry CategoryTheory New New.Variety NumberField IsLocalRing

namespace TorsionFields.Geometry.CMModel

variable {R : Type} [CommRing R] [IsLocalRing R] {k : Type} [Field k]

/-- An idempotent linear endomorphism of a finite module over a local ring cannot
have nonzero image if its reduction is zero. No freeness is needed. -/
theorem idempotent_eq_zero_of_range_le_maximalIdeal {M : Type} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (d : M →ₗ[R] M) (hd : ∀ x, d (d x) = d x)
    (red : ∀ x, d x ∈ maximalIdeal R • (⊤ : Submodule R M)) : d = 0 := by
  apply LinearMap.range_eq_bot.mp
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R)
  · rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map d
  · rw [LinearMap.range_eq_map, ← Submodule.map_smul'']
    rintro _ ⟨x, _, rfl⟩
    exact ⟨d x, red x, hd x⟩
  · rw [jacobson_eq_maximalIdeal _ bot_ne_top]

open CategoryTheory.Limits in
/-- A test scheme over the closed point is covered by one over any chosen
extension of the residue field, without discarding nilpotents. -/
private theorem specialFiber_cover (ρ : R →+* k) [IsLocalHom ρ]
    {B : Type} [CommRing B] [Algebra R B] (hB : maximalIdeal R ≤ RingHom.ker (algebraMap R B)) :
    ∃ (T : Over (Spec (.of k))) (u : (Over.map (specMap ρ)).obj T ⟶ specOver R B), Epi u := by
  obtain ⟨l, hl⟩ : ∃ l : Spec (.of B) ⟶ Spec (.of (ResidueField R)),
      l ≫ specMap (residue R) = (specOver R B).hom := le_ker_iff_factors.mp hB
  let β := specMap (ResidueField.lift ρ)
  have comm : β ≫ specMap (residue R) = specMap ρ := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ResidueField.lift_comp_residue]
  have : Flat β := Flat.SpecMap_iff.mpr (by
    let _ := (ResidueField.lift ρ).toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat (ResidueField R) k)))
  have : Surjective β := ⟨fun y ↦ ⟨closedPoint k, Subsingleton.elim _ _⟩⟩
  let T := Over.mk (pullback.snd l β)
  let u : (Over.map (specMap ρ)).obj T ⟶ specOver R B := Over.homMk (pullback.fst l β) (by
    rw [← hl, pullback.condition_assoc, comm]; rfl)
  have : Epi u.left := Flat.epi_of_flat_of_surjective (pullback.fst l β)
  exact ⟨T, u, Over.epi_of_epi_left u⟩

/-- On the finite scheme `Spec S` over a local ring, a pointed idempotent
endomorphism `e` is the zero map `z` if this holds on the special fibre, even
after extending its residue field. The hypotheses on `z` only express absorption
and idempotence; the scheme need not carry a group structure. -/
theorem idempotent_eq_of_specialFiber (ρ : R →+* k) [IsLocalHom ρ]
    {S : Type} [CommRing S] [Algebra R S] [Module.Finite R S]
    {e z : specOver R S ⟶ specOver R S} (he : e ≫ e = e) (hez : e ≫ z = z)
    (hze : z ≫ e = z) (hz : z ≫ z = z)
    (special : ∀ {T : Over (Spec (.of k))} (t : (Over.map (specMap ρ)).obj T ⟶ specOver R S),
      t ≫ e = t ≫ z) : e = z := by
  let J := (maximalIdeal R).map (algebraMap R S)
  let q := Ideal.Quotient.mkₐ R J
  have hJ : maximalIdeal R ≤ RingHom.ker (algebraMap R (S ⧸ J)) := by
    intro r hr
    rw [RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hr
  obtain ⟨T, u, hu⟩ := specialFiber_cover ρ hJ
  have hq : specOver.map q ≫ e = specOver.map q ≫ z := by
    apply (cancel_epi u).mp
    simpa only [Category.assoc] using special (u ≫ specOver.map q)
  obtain ⟨f, rfl⟩ := specOver.map_bijective.surjective e
  obtain ⟨g, rfl⟩ := specOver.map_bijective.surjective z
  rw [specOver.map_comp] at he hez hze hz
  rw [specOver.map_comp, specOver.map_comp] at hq
  have ff := specOver.map_bijective.injective he
  have fg := specOver.map_bijective.injective hez
  have gf := specOver.map_bijective.injective hze
  have gg := specOver.map_bijective.injective hz
  have red := specOver.map_bijective.injective hq
  have zero : f.toLinearMap - g.toLinearMap = 0 := by
    apply idempotent_eq_zero_of_range_le_maximalIdeal
    · intro x
      change f (f x - g x) - g (f x - g x) = f x - g x
      rw [map_sub, map_sub, ← AlgHom.comp_apply, ff, ← AlgHom.comp_apply f g, fg,
        ← AlgHom.comp_apply g f, gf, ← AlgHom.comp_apply g g, gg, sub_self, sub_zero]
    · intro x
      rw [Ideal.smul_top_eq_map]
      exact Ideal.Quotient.eq.mp (DFunLike.congr_fun red x)
  exact congrArg specOver.map (AlgHom.ext fun x ↦ LinearMap.congr_fun (sub_eq_zero.mp zero) x)

/-- A reduced finite quotient has a weak inverse for each element: invert
on each nonzero field factor and take zero on the remaining factors. -/
private theorem exists_weakInverse {Q : Type} [CommRing Q] [Finite Q] [_root_.IsReduced Q]
    (x : Q) : ∃ y : Q, x * y * x = x := by
  let _ := IsArtinianRing.fieldOfSubtypeIsMaximal Q
  let d := IsArtinianRing.equivPi Q
  obtain ⟨y, hy⟩ := d.surjective (fun i ↦ (d x i)⁻¹)
  refine ⟨y, d.injective ?_⟩
  rw [map_mul, map_mul, hy]
  funext i
  exact mul_inv_mul_cancel (d x i)

section Kernel

variable {O : Type} [CommRing O]
  {A : Over (Spec (.of R))} [AddObj A] [ModuleObj O A] [IsSeparated A.hom]
  {ρ : R →+* k} [IsLocalHom ρ]
  {A₀ : Over (Spec (.of k))} [AddObj A₀] [ModuleObj O A₀]
  {π₀ : (Over.map (specMap ρ)).obj A₀ ⟶ A}

/-- If `O/p` is regular, an order element killing the special-fibre kernel
of `[p]` kills the entire finite kernel over the local base. In particular,
this argument does not require `[p]` to be étale. -/
theorem kills_nsmul_kernel_of_specialFiber (special : IsGroupBaseChange (R := O) _ π₀)
    {p : ℕ} (finite : IsFinite (p • 𝟙 A).left)
    (regular : ∀ x : O ⧸ Ideal.span {(p : O)}, ∃ y, x * y * x = x)
    {a : O} (kill : ∀ {T : Over (Spec (.of k))} (x : T ⟶ A₀), p • x = 0 → a • x = 0)
    {T : Over (Spec (.of R))} (x : T ⟶ A) (hx : p • x = 0) : a • x = 0 := by
  let I := Ideal.span {(p : O)}
  obtain ⟨y, h⟩ := regular (Ideal.Quotient.mk I a)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨S, ι, ker⟩ := exists_finite_kernel_ring (f := p • 𝟙 A) finite
  have := ker.finite
  have := ker.isClosedImmersion
  have : Mono ι := Over.mono_of_mono_left _
  have hi : p • ι = 0 := by simpa only [comp_nsmul, Category.comp_id] using ker.comp_eq_zero
  have aba : a • b • a • ι = a • ι := by
    apply sub_eq_zero.mp
    rw [← mul_smul, ← mul_smul, ← sub_smul, hc, mul_comm, mul_smul,
      Nat.cast_smul_eq_nsmul, hi, smul_zero]
  obtain ⟨e, he⟩ := ker.exists_comp_eq (b • a • ι) (by
    rw [comp_nsmul, Category.comp_id, smul_comm p b, smul_comm p a, hi, smul_zero, smul_zero])
  obtain ⟨z, hz⟩ := ker.exists_comp_eq (0 : specOver R S ⟶ A) (by
    rw [comp_nsmul, Category.comp_id, smul_zero])
  have eqn : e = z := by
    apply idempotent_eq_of_specialFiber ρ
    · apply (cancel_mono ι).mp
      rw [Category.assoc, he, ModuleObj.comp_smul, ModuleObj.comp_smul, he, aba]
    · apply (cancel_mono ι).mp
      rw [Category.assoc, hz, comp_zero]
    · apply (cancel_mono ι).mp
      rw [Category.assoc, he, ModuleObj.comp_smul, ModuleObj.comp_smul, hz, smul_zero, smul_zero]
    · apply (cancel_mono ι).mp
      rw [Category.assoc, hz, comp_zero]
    · intro U t
      obtain ⟨v, hv⟩ := (special.pointEquiv (T := U)).surjective (t ≫ ι)
      have pv : p • v = 0 := by
        apply special.pointEquiv.injective
        rw [map_nsmul, hv, map_zero, ← comp_nsmul, hi, comp_zero]
      apply (cancel_mono ι).mp
      rw [Category.assoc, Category.assoc, he, hz, comp_zero, ModuleObj.comp_smul,
        ModuleObj.comp_smul, ← hv, ← map_smul, kill v pv, map_zero, smul_zero]
  have ai : a • ι = 0 := by rw [← aba, ← he, eqn, hz, smul_zero]
  obtain ⟨u, rfl⟩ := ker.exists_comp_eq x (by rw [comp_nsmul, Category.comp_id, hx])
  rw [← ModuleObj.comp_smul, ai, comp_zero]

end Kernel

/-- At every unramified prime, full rank-one division on the generic fibre
forces the order to act faithfully modulo `p` on the special-fibre kernel
scheme. Both fibres may be given by arbitrary order-linear Cartesian markings.
The local base need not be complete or Henselian. -/
theorem dvd_of_kills_special_nsmul_kernel {E : Type} [Field E] [NumberField E]
    {A : Over (Spec (.of R))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {ρ : R →+* k} [IsLocalHom ρ]
    {A₀ : Over (Spec (.of k))} [AddObj A₀] [ModuleObj (𝓞 E) A₀]
    {π₀ : (Over.map (specMap ρ)).obj A₀ ⟶ A}
    (special : IsGroupBaseChange (R := 𝓞 E) _ π₀)
    {K L : Type} [Field K] [Field L] [Algebra K L]
    {b : Spec (.of K) ⟶ Spec (.of R)}
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {π : (Over.map b).obj X ⟶ A} (generic : IsGroupBaseChange (R := 𝓞 E) _ π)
    {p : ℕ} (hp : p ≠ 0) [_root_.IsReduced (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)})]
    (free : Nonempty ((𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) ≃ₗ[𝓞 E] divisionPoints X L p))
    {a : 𝓞 E} (kill : ∀ {T : Over (Spec (.of k))} (x : T ⟶ A₀), p • x = 0 → a • x = 0) :
    (p : 𝓞 E) ∣ a := by
  let I := Ideal.span {(p : 𝓞 E)}
  have : Finite (𝓞 E ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp))
  obtain ⟨d⟩ := free
  let x := d 1
  have hx : p • x.val = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (𝓞 E)]
    exact x.property
  have ax : a • x = 0 := by
    apply Subtype.ext
    change a • x.val = 0
    apply generic.pointEquiv.injective
    rw [map_smul, map_zero]
    exact kills_nsmul_kernel_of_specialFiber special (isFinite_nsmul_id A hp)
      exists_weakInverse kill _ (by rw [← map_nsmul, hx, map_zero])
  have ha : a • (1 : 𝓞 E ⧸ I) = 0 := by
    apply d.injective
    rw [d.map_smul, d.map_zero]
    exact ax
  rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at ha
  exact Ideal.mem_span_singleton.mp ha

end TorsionFields.Geometry.CMModel
