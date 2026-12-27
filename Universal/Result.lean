import Universal.Analytic
import Universal.FixedField
import Universal.Specialization
import Universal.Point
import Universal.Compute

/-! Main theorem, except for the arithmetic existence input discharged in
`Universal`. All objects in these statements use the fixed function of §2. -/
noncomputable section
namespace TorsionFields
open IntermediateField Complex Finset
open scoped Classical

/-- The arithmetic arguments in the entire, periodic coordinate are exactly the rationals. -/
def periodicValue (X z : ℂ) := F X (exp (2 * Real.pi * I * z))

theorem torsion_arguments :
    Set.range (fun r : ℚ => exp (2 * Real.pi * I * (r:ℂ))) = torsion := by
  ext q
  constructor
  · rintro ⟨r,rfl⟩
    refine ⟨r.den,r.den_pos,?_⟩
    rw [← exp_nat_mul,exp_eq_one_iff]
    refine ⟨r.num,?_⟩
    have he : (r.den:ℂ) * (r:ℂ) = r.num := by
      rw [Rat.cast_def,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_pos.ne')]
    linear_combination (2 * Real.pi * I) * he
  · rintro ⟨n,hn,hq⟩
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨a,_,ha⟩ := (principal_primitive n).eq_pow_of_pow_eq_one hq
    refine ⟨(a:ℚ)/n,?_⟩
    rw [← ha,principal,Hilbert12.TorsionSeparation.principal,← exp_nat_mul]
    push_cast
    congr 1
    ring

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}

omit [NumberField K] in
lemma rational_generation (x : K) :
    adjoin K (Set.range fun t : ℚ => periodicValue (algebraMap K ℂ x) t) = generated K x := by
  rw [generated,← torsion_arguments,← Set.range_comp]
  rfl

/-- Pointwise closed form of the specialization theorem. The equality is an equality
of intermediate fields and uses the actual subgroup `D x` of `Gal(KAb K/K)`. -/
structure Result (x : K) (hx : ‖algebraMap K ℂ x‖ < 1) : Prop where
  finite_signs : Finite (D x)
  algebraic : ∀ q ∈ torsion, IsAlgebraic K (F (algebraMap K ℂ x) q)
  abelian : ∀ q ∈ torsion, F (algebraMap K ℂ x) q ∈ KAb K
  equality : generated K x = signedField x
  every_infinite : ∀ S : Set ℂ, S ⊆ torsion → S.Infinite →
    adjoin K (F (algebraMap K ℂ x) '' S) = signedField x
  rational : adjoin K (Set.range fun t : ℚ => periodicValue (algebraMap K ℂ x) t) = signedField x
  exact_levels : ∀ n [NeZero n], 2 ≤ n → ExactFields x hx n
  uniform : ∀ n ≥ (6 * Module.finrank ℚ K)^28, ∀ q : ℂ, IsPrimitiveRoot q n →
    K⟮F (algebraMap K ℂ x) q⟯ = levelField x hx n ⊔ K⟮q⟯
  tower : Monotone (levelField x hx)
  divides : ∀ n n' [NeZero n'], 2 ≤ n → n ∣ n' →
    K⟮F (algebraMap K ℂ x) (principal n)⟯ ≤ K⟮F (algebraMap K ℂ x) (principal n')⟯
  target : ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L],
    L ≤ signedField x → Specialization x L
  finite_subfield : ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L], L ≤ signedField x →
    IsAbelianGalois K L ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℂ, IsPrimitiveRoot q n →
      TraceConclusion L (F (algebraMap K ℂ x) q)
  action : ∀ n [NeZero n], ∀ σ : Gal(ℂ/K), PointRule (algebraMap K ℂ x) n σ.toRingEquiv
  continuation : ∀ q : ℂ, q ≠ 0 → ∀ γ : Path (1:ℂ) 1,
    (∀ i : Label, ∀ t : unitInterval, 1 + γ t * slope (algebraMap K ℂ x) i ≠ 0) →
    ∃ g, Continues γ (germ (algebraMap K ℂ x) q) g
  finite_projection : ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L]
    (n : ℕ) [NeZero n] (g : Gal(L/K)),
    (∀ q : ℂ, q^n = 1 → Ground.compute (Ground.table x hx L n) (algebraMap K ℂ x) q g =
      projected L (F (algebraMap K ℂ x) q) g) ∧
    Ground.computeMean (Ground.table x hx L n) (algebraMap K ℂ x) g =
      projected L (primitiveMean (algebraMap K ℂ x) n) g

lemma signed_abelian {L : IntermediateField K ℂ} [FiniteDimensional K L]
    (hL : L ≤ signedField x) : IsAbelianGalois K L := by
  apply isAbelianGalois_of_complex_commute
  intro z hz
  exact commute_of_mem_abelian (KAb K) (mem_KAb.mpr ((mem_signedField x).mp (hL hz)).1)

theorem Coverage.result (hc : Coverage x) (hx : ‖algebraMap K ℂ x‖ < 1) : Result x hx := by
  have hS (S : Set ℂ) (hs : S ⊆ torsion) (hi : S.Infinite) :
      adjoin K (F (algebraMap K ℂ x) '' S) = signedField x := by
    ext z
    rw [mem_signedField,← hc.infinite hx hs hi]
    rfl
  have he : generated K x = signedField x := hS torsion (Set.Subset.refl _) torsion_infinite
  have ht (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L]
      (h : L ≤ signedField x) := hc.specializes hx ((compatible_iff_le L).mpr h)
  refine ⟨D_finite x, fun _ hq => isAlgebraic_F x hx hq, ?_, he, hS,
    (rational_generation x).trans he, fun n _ hn => exact_fields x hx n hn,
    fun _ hn _ hq => uniform_field hx hn hq, levelField_mono x hx,
    fun _ _ _ hn hd => principal_field_mono x hx hn hd, ht, ?_,
    fun n _ σ => point_rule x hx n σ, fun _ hq _ hγ => germ_continues hx hq hγ,
    fun _ _ _ n _ g => ⟨fun _ hq => Ground.compute_correct x hx g hq,
      Ground.computeMean_correct x hx g n⟩⟩
  · intro q hq
    exact mem_KAb.mpr ((mem_signedField x).mp (he ▸ (subset_adjoin K _
      (show F (algebraMap K ℂ x) q ∈ F (algebraMap K ℂ x) '' torsion from ⟨q,hq,rfl⟩)))).1
  · intro L _ hl
    have := signed_abelian hl
    exact ⟨this,(ht L hl).all_large⟩

/-- No prescribed modulus or extension is used to choose the base point. -/
structure Unrestricted (x : K) : Prop where
  good : Good x
  no_loss : D x = ⊥
  generation : generated K x = KAb K
  every_infinite : ∀ S : Set ℂ, S ⊆ torsion → S.Infinite → adjoin K (F (algebraMap K ℂ x) '' S) = KAb K
  rational : adjoin K (Set.range fun t : ℚ => periodicValue (algebraMap K ℂ x) t) = KAb K
  all_targets : ∀ (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsAbelianGalois K L],
    Specialization x L

theorem Result.unrestricted (hx : Good x) (h : Result x hx.2.1) : Unrestricted x := by
  have he : signedField x = KAb K := by ext; rw [mem_signedField,mem_KAb,hx.unrestricted]
  refine ⟨hx,hx.D_eq_bot,h.equality.trans he,fun S hS hi => (h.every_infinite S hS hi).trans he,
    h.rational.trans he,fun L _ _ => h.target L ?_⟩
  rw [he]
  exact abelian_le_KAb L

end TorsionFields
