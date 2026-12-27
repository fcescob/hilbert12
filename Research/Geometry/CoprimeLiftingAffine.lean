import Research.Geometry.CoprimeLiftingSpecialization

/-! Simultaneous lifting on affine charts of a commutative square of finite covers. -/
noncomputable section
namespace TorsionFields.Geometry.CoprimeLifting
open scoped nonZeroDivisors

variable {K E L F : Type*} [Field K] [Field E] [Field L] [Field F]

/-- The extension degree, with the embedding specified even for endomorphisms. -/
def fieldDegree (i : K →+* E) : ℕ :=
  let : Algebra K E := i.toAlgebra
  Module.finrank K E

lemma fieldDegree_comp (i : K →+* E) (j : E →+* F) :
    fieldDegree (j.comp i) = fieldDegree i * fieldDegree j := by
  let : Algebra K E := i.toAlgebra
  let : Algebra E F := j.toAlgebra
  let : Algebra K F := (j.comp i).toAlgebra
  have : IsScalarTower K E F := .of_algebraMap_eq' rfl
  exact (Module.finrank_mul_finrank K E F).symm

lemma fieldDegree_id : fieldDegree (RingHom.id K) = 1 := by
  change Module.finrank K K = 1
  exact Module.finrank_self K

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [IsDomain R] [IsDomain A] [IsDomain B] [IsDomain C]
  [Algebra R K] [IsFractionRing R K] [Algebra A E] [IsFractionRing A E]
  [Algebra B L] [IsFractionRing B L] [Algebra C F] [IsFractionRing C F]

private lemma fraction_finite (R A : Type*) [CommRing R] [CommRing A]
    [IsDomain R] [IsDomain A] [Algebra R A] [Module.Finite R A]
    [Algebra R K] [IsFractionRing R K] [Algebra A E] [IsFractionRing A E]
    [Algebra R E] [Algebra K E] [IsScalarTower R K E] [IsScalarTower R A E] :
    Module.Finite K E := by
  have : FaithfulSMul R E := FaithfulSMul.trans R K E
  have : FaithfulSMul R A := FaithfulSMul.tower_bot R A E
  exact Module.Finite.of_isLocalization R A R⁰

/-- `R → A,B → C` is a square of domains, finite over the normal domain `R`.
The primed maps are the given maps on their fraction fields. Compatible maps
into an algebraically closed field with infinite base image lift to `C`.
Neither flatness nor normality of `A`, `B` or `C` is required. -/
theorem affine [IsIntegrallyClosed R] {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (f : R →+* A) (h : R →+* B) (c : R →+* C) (a : A →+* C) (b : B →+* C)
    (hf : f.Finite) (hh : h.Finite) (hc : c.Finite)
    (f' : K →+* E) (h' : K →+* L) (c' : K →+* F) (a' : E →+* F) (b' : L →+* F)
    (ha' : a'.comp f' = c') (hb' : b'.comp h' = c')
    (ef : ∀ x, f' (algebraMap R K x) = algebraMap A E (f x))
    (eh : ∀ x, h' (algebraMap R K x) = algebraMap B L (h x))
    (ec : ∀ x, c' (algebraMap R K x) = algebraMap C F (c x))
    (ea : ∀ x, a' (algebraMap A E x) = algebraMap C F (a x))
    (eb : ∀ x, b' (algebraMap B L x) = algebraMap C F (b x))
    (hcop : (fieldDegree f').Coprime (fieldDegree h'))
    (u : A →+* Ω) (v : B →+* Ω) (huv : u.comp f = v.comp h)
    (hinf : (Set.range (u.comp f)).Infinite) :
    ∃ w : C →+* Ω, w.comp a = u ∧ w.comp b = v := by
  let : Algebra R A := f.toAlgebra
  let : Algebra R B := h.toAlgebra
  let : Algebra R C := c.toAlgebra
  have : Module.Finite R A := hf
  have : Module.Finite R B := hh
  have : Module.Finite R C := hc
  let : Algebra K E := f'.toAlgebra
  let : Algebra K L := h'.toAlgebra
  let : Algebra K F := c'.toAlgebra
  let : Algebra R E := Algebra.compHom E (algebraMap R K)
  let : Algebra R L := Algebra.compHom L (algebraMap R K)
  let : Algebra R F := Algebra.compHom F (algebraMap R K)
  have : IsScalarTower R K E := .of_algebraMap_eq' rfl
  have : IsScalarTower R K L := .of_algebraMap_eq' rfl
  have : IsScalarTower R K F := .of_algebraMap_eq' rfl
  have : IsScalarTower R A E := .of_algebraMap_eq ef
  have : IsScalarTower R B L := .of_algebraMap_eq eh
  have : IsScalarTower R C F := .of_algebraMap_eq ec
  have : Module.Finite K E := fraction_finite R A
  have : Module.Finite K L := fraction_finite R B
  have : Module.Finite K F := fraction_finite R C
  let i : E →ₐ[K] F := ⟨a', DFunLike.congr_fun ha'⟩
  let j : L →ₐ[K] F := ⟨b', DFunLike.congr_fun hb'⟩
  let : Algebra R Ω := (u.comp f).toAlgebra
  let U : A →ₐ[R] Ω := ⟨u, fun _ => rfl⟩
  let V : B →ₐ[R] Ω := ⟨v, DFunLike.congr_fun huv.symm⟩
  let D := AlgebraicClosure K
  have : FaithfulSMul R D := FaithfulSMul.trans R K D
  have : FaithfulSMul R (integralClosure R D) := FaithfulSMul.tower_bot R _ D
  obtain ⟨ρ⟩ := extend_specialization (R := R) (Ω := Ω) (integralClosure R D)
  obtain ⟨σ, hσ⟩ := specializes K E ρ U hinf
  obtain ⟨τ, hτ⟩ := specializes K L ρ V hinf
  obtain ⟨w, hw, hw'⟩ := combine i j hcop σ τ
  refine ⟨(ρ.comp (integralMap w)).toRingHom, RingHom.ext fun x => ?_, RingHom.ext fun y => ?_⟩
  · have e : integralMap (R := R) w (a x) = integralMap σ x := by
      apply Subtype.ext
      change w (algebraMap C F (a x)) = σ (algebraMap A E x)
      rw [← ea]
      exact hw _
    exact (congrArg ρ e).trans (DFunLike.congr_fun hσ x)
  · have e : integralMap (R := R) w (b y) = integralMap τ y := by
      apply Subtype.ext
      change w (algebraMap C F (b y)) = τ (algebraMap B L y)
      rw [← eb]
      exact hw' _
    exact (congrArg ρ e).trans (DFunLike.congr_fun hτ y)

end TorsionFields.Geometry.CoprimeLifting

#print axioms TorsionFields.Geometry.CoprimeLifting.affine
