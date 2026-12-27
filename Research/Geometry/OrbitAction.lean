import Research.Geometry.Coordinates
import Research.Geometry.FrobeniusGeneration
import Research.Geometry.CofiniteComparison
import Research.Geometry.RayMonoid
import Universal.FixedField

/-! From the comparison on geometric points to the global Galois action.
Only generation by a cofinite set of Frobenius lifts is needed; no individual
Chebotarev class is specified. -/
noncomputable section
namespace TorsionFields.Geometry
open NumberField IntermediateField Filter
open scoped Classical Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem exists_frobAt [IsGalois K L] (v : Place K) (w : Place L)
    (h : w.asIdeal.LiesOver v.asIdeal) : ∃ σ : Gal(L/K), FrobAt v w σ := by
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) w.asIdeal
  refine ⟨σ,h,fun x => ?_⟩
  have he := hσ x
  rwa [← w.asIdeal.over_def v.asIdeal] at he

theorem exists_place_above (L : Type) [Field L] [NumberField L] [Algebra K L] (v : Place K) :
    ∃ w : Place L, w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨q,hq,hqv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨⟨q,hq.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q⟩,hqv⟩

namespace Model
variable (Y : Model K)

section Actions
variable {F : Type} [Field F] [Algebra K F]

lemma change_one (P : Y.Pt F) : Y.change (1 : Gal(F/K)).toAlgHom P = P := Y.change_id P

lemma change_mul (σ τ : Gal(F/K)) (P : Y.Pt F) :
    Y.change (σ*τ).toAlgHom P = Y.change σ.toAlgHom (Y.change τ.toAlgHom P) :=
  Y.change_comp τ.toAlgHom σ.toAlgHom P

lemma act_comm (a b : Id K) (P : Y.Pt F) : Y.act b (Y.act a P) = Y.act a (Y.act b P) := by
  rw [← Y.act_mul,mul_comm,Y.act_mul]

lemma change_pow_eq_act {P : Y.Pt F} {a : Id K} {σ : Gal(F/K)}
    (h : Y.change σ.toAlgHom P = Y.act a P) (n : ℕ) :
    Y.change (σ^n).toAlgHom P = Y.act (a^n) P := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Y.change_one,Y.act_one]
  | succ n ih => rw [pow_succ',pow_succ',Y.change_mul,ih,Y.change_act,h,Y.act_mul]

lemma returns_act {P : Y.Pt F} {v : Place K} (h : Y.Returns P v) (a : Id K) :
    Y.Returns (Y.act a P) v := by
  obtain ⟨n,hn,he⟩ := h
  exact ⟨n,hn,by rw [Y.act_comm,he]⟩

lemma returns_change {E : Type} [Field E] [Algebra K E]
    (i : F →ₐ[K] E) (P : Y.Pt F) (v : Place K) :
    Y.Returns (Y.change i P) v ↔ Y.Returns P v := by
  simp only [Returns,← Y.change_act,(Y.change_injective i).eq_iff]

lemma finite_orbit_change {E : Type} [Field E] [Algebra K E] (i : F →ₐ[K] E) (P : Y.Pt F) :
    (Set.range fun a => Y.act a (Y.change i P)).Finite ↔ (Set.range fun a => Y.act a P).Finite := by
  simp_rw [← Y.change_act]
  rw [Set.range_comp' (Y.change i) (fun a => Y.act a P)]
  exact Set.finite_image_iff (Y.change_injective i).injOn

end Actions

lemma orbit_contains_conjugates [IsGalois K L] (P : Y.Pt L)
    (h : ∀ᶠ v in cofinite, Y.Compares P v) (σ : Gal(L/K)) :
    ∃ a : Id K, Y.change σ.toAlgHom P = Y.act a P := by
  let S : Set Gal(L/K) := {τ | ∃ a : Id K, Y.change τ.toAlgHom P = Y.act a P}
  have ho : (1 : Gal(L/K)) ∈ S := ⟨1,by rw [Y.change_one,Y.act_one]⟩
  have hm : S * S = S := by
    refine Set.Subset.antisymm ?_ (fun τ hτ => ⟨1,ho,τ,hτ,one_mul _⟩)
    rintro _ ⟨τ,⟨a,ha⟩,ρ,⟨b,hb⟩,rfl⟩
    exact ⟨a*b,by rw [Y.change_mul,hb,Y.change_act,ha,Y.act_mul]⟩
  let H := subgroupOfIdempotent S ⟨1,ho⟩ hm
  let T := {v | ¬Y.Compares P v}
  have ht : T.Finite := h
  suffices hh : ⊤ ≤ H from hh (Subgroup.mem_top σ)
  rw [← frobenius_generate K L T ht]
  apply (Subgroup.closure_le _).mpr
  rintro τ ⟨v,w,hv,hτ⟩
  have hv' : Y.Compares P v := not_not.mp hv
  exact ⟨primeId v,(hv' w τ hτ).symm⟩

lemma compares_returns [IsGalois K L] (P : Y.Pt L) {v : Place K} (h : Y.Compares P v) :
    Y.Returns P v := by
  obtain ⟨w,hw⟩ := exists_place_above L v
  obtain ⟨σ,hσ⟩ := exists_frobAt v w hw
  refine ⟨orderOf σ,orderOf_pos σ,?_⟩
  rw [← Y.change_pow_eq_act (h w σ hσ).symm,pow_orderOf_eq_one,Y.change_one]

variable [Algebra K ℂ]

theorem galois_definition (P : Y.Pt ℂ) (hP : Y.Defined P) :
    ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧ IsGalois K E ∧ Y.Descends P E := by
  have := (Y.defined_iff P).mp hP
  let F := Y.pointField P
  have hn : IsNormalClosure K F (normalClosure K F ℂ) :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal K (normalClosure K F ℂ) := hn.normal
  exact ⟨normalClosure K F ℂ,inferInstance,⟨⟩,(Y.descends_iff P _).mpr F.le_normalClosure⟩

lemma change_restrict {E : IntermediateField K ℂ} [Normal K E]
    (σ : Gal(ℂ/K)) (P : Y.Pt E) :
    Y.change σ.toAlgHom (Y.change E.val P) = Y.change E.val (Y.change (σ.restrictNormal E).toAlgHom P) := by
  rw [← Y.change_comp,← Y.change_comp]
  exact congrArg (fun i : E →ₐ[K] ℂ => Y.change i P)
    (AlgHom.ext fun x => (AlgEquiv.restrictNormal_apply E σ x).symm)

lemma pointField_abelian_of_orbit (P : Y.Pt ℂ) (hP : Y.Defined P)
    (hσ : ∀ σ : Gal(ℂ/K), ∃ a, Y.change σ.toAlgHom P = Y.act a P) :
    IsAbelianGalois K (Y.pointField P) := by
  have := (Y.defined_iff P).mp hP
  apply isAbelianGalois_of_complex_commute
  intro z hz σ τ
  obtain ⟨a,ha⟩ := hσ σ
  obtain ⟨b,hb⟩ := hσ τ
  have he : Y.change (σ*τ).toAlgHom P = Y.change (τ*σ).toAlgHom P := by
    rw [Y.change_mul,Y.change_mul,hb,ha,Y.change_act,Y.change_act,ha,hb,Y.act_comm]
  exact (Y.change_eq_change_iff _ _ P).mp he z hz

/-- On every finite orbit all Galois translates are actual ideal translates.
No properness is needed. -/
theorem finiteOrbit_action (P : Y.Pt ℂ) (hP : Y.Defined P) (h : Y.FiniteOrbit P) :
    (∀ σ : Gal(ℂ/K), ∃ a : Id K, Y.change σ.toAlgHom P = Y.act a P) ∧
    ∀ᶠ v in cofinite, Y.Returns P v := by
  obtain ⟨E,_,_,Q,rfl⟩ := Y.galois_definition P hP
  have : NumberField E := NumberField.of_module_finite K E
  have hc := Y.eventually_compares Q ((Y.finite_orbit_change E.val Q).mp h)
  constructor
  · intro σ
    obtain ⟨a,ha⟩ := Y.orbit_contains_conjugates Q hc (σ.restrictNormal E)
    exact ⟨a,by rw [Y.change_restrict,ha,Y.change_act]⟩
  · exact hc.mono fun v hv => (Y.returns_change E.val Q v).mpr (Y.compares_returns Q hv)

theorem finiteOrbit_abelian (P : Y.Pt ℂ) (hP : Y.Defined P) (h : Y.FiniteOrbit P) :
    IsAbelianGalois K (Y.pointField P) :=
  Y.pointField_abelian_of_orbit P hP (Y.finiteOrbit_action P hP h).1

theorem finiteField_le_KAb : Y.finiteField ≤ KAb K := by
  refine (Y.fieldOf_le_iff _ _).mpr fun P hd h => ?_
  have := (Y.defined_iff P).mp hd
  have := Y.finiteOrbit_abelian P hd h
  exact abelian_le_KAb _

theorem periodicField_le_KAb : Y.periodicField ≤ KAb K :=
  Y.periodicField_le_finiteField.trans Y.finiteField_le_KAb

theorem finiteField_abelian : IsAbelianGalois K Y.finiteField :=
  IsAbelianGalois.of_algHom (inclusion Y.finiteField_le_KAb)

theorem periodicField_abelian : IsAbelianGalois K Y.periodicField :=
  IsAbelianGalois.of_algHom (inclusion Y.periodicField_le_KAb)

#print axioms finiteField_abelian
#print axioms periodicField_abelian

end Model
end TorsionFields.Geometry
