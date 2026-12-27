import Research.Geometry.TangentDisk
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Derivations at a point with explicit coefficient map. In particular there
is no global algebra instance for the action of a stalk on a field. -/
noncomputable section
namespace TorsionFields.Geometry.TangentMatrix
open TrivSqZeroExt TensorProduct
open scoped Classical

variable {R A S D E : Type} [CommRing R] [CommRing A] [CommRing S] [Field D] [Field E]

/-- `R`-derivations from `A` to the field `D` made an `A`-module via `p`. -/
def Space (i : R →+* A) (p : A →+* D) : Submodule D (A → D) where
  carrier := {d | (∀ x y, d (x + y) = d x + d y) ∧
    (∀ x y, d (x * y) = p x * d y + p y * d x) ∧ ∀ r, d (i r) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro d e ⟨hd, hd', hd''⟩ ⟨he, he', he''⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply, hd, he, hd', he', hd'', he'']
    exact ⟨fun _ _ => add_add_add_comm .., fun _ _ => by ring, fun _ => zero_add _⟩
  smul_mem' := by
    rintro c d ⟨hd, hd', hd''⟩
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, hd, hd', hd'']
    exact ⟨fun _ _ => mul_add .., fun _ _ => by ring, fun _ => mul_zero _⟩

variable {i : R →+* A} {p : A →+* D}

/-- The ring map of a first-order deformation. -/
def dualHom (v : Space i p) : A →+* DualNumber D where
  toFun x := ⟨p x, v.val x⟩
  map_zero' := TrivSqZeroExt.ext (map_zero p) (by simpa using v.property.2.2 0)
  map_one' := TrivSqZeroExt.ext (map_one p) (by simpa using v.property.2.2 1)
  map_add' x y := TrivSqZeroExt.ext (map_add p x y) (v.property.1 x y)
  map_mul' x y := TrivSqZeroExt.ext (map_mul p x y) <|
    (v.property.2.1 x y).trans <| (congrArg (p x * v.val y + ·) (mul_comm (p y) (v.val x))).trans
      (DualNumber.snd_mul (⟨p x, v.val x⟩ : DualNumber D) ⟨p y, v.val y⟩).symm

@[simp] lemma dualHom_fst (v : Space i p) (x : A) : (dualHom v x).fst = p x := rfl
@[simp] lemma dualHom_snd (v : Space i p) (x : A) : (dualHom v x).snd = v.val x := rfl

lemma dualHom_injective : Function.Injective (dualHom (i := i) (p := p)) := by
  intro v w h
  exact Subtype.ext (funext fun x => congrArg TrivSqZeroExt.snd (RingHom.congr_fun h x))

lemma dualHom_base (v : Space i p) : (dualHom v).comp i = (Dual.base D).comp (p.comp i) :=
  RingHom.ext fun x => TrivSqZeroExt.ext rfl (v.property.2.2 x)

lemma dualHom_smul (v : Space i p) (c : D) :
    dualHom (c • v) = (Dual.change (RingHom.id D) c).comp (dualHom v) := by
  apply RingHom.ext
  intro x
  apply TrivSqZeroExt.ext <;> simp

def ofDual (g : A →+* DualNumber D) (h : (Dual.reduce D).comp g = p)
    (hb : g.comp i = (Dual.base D).comp (p.comp i)) : Space i p := by
  refine ⟨fun x => (g x).snd, fun x y => by simp only [map_add, snd_add], fun x y => ?_,
    fun r => congrArg TrivSqZeroExt.snd (RingHom.congr_fun hb r)⟩
  have he (a : A) : (g a).fst = p a := RingHom.congr_fun h a
  simp only [map_mul, DualNumber.snd_mul, he, mul_comm (g x).snd]

lemma dualHom_ofDual (g : A →+* DualNumber D) (h : (Dual.reduce D).comp g = p)
    (hb : g.comp i = (Dual.base D).comp (p.comp i)) : dualHom (ofDual g h hb) = g :=
  RingHom.ext fun x => TrivSqZeroExt.ext (RingHom.congr_fun h.symm x) rfl

/-- Pull a derivation back along an endomorphism fixing the point and the base. -/
def precomp (f : A →+* A) (hi : f.comp i = i) (hp : p.comp f = p) :
    Module.End D (Space i p) where
  toFun v := ⟨v.val ∘ f, fun x y => by simp only [Function.comp_apply, map_add, v.property.1],
    fun x y => by
      have he (z) : p (f z) = p z := RingHom.congr_fun hp z
      simp only [Function.comp_apply, map_mul, v.property.2.1, he],
    fun r => by
      have he : f (i r) = i r := RingHom.congr_fun hi r
      exact (congrArg v.val he).trans (v.property.2.2 r)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dualHom_precomp (f : A →+* A) (hi : f.comp i = i) (hp : p.comp f = p) (v : Space i p) :
    dualHom (precomp f hi hp v) = (dualHom v).comp f :=
  RingHom.ext fun x => TrivSqZeroExt.ext (RingHom.congr_fun hp.symm x) rfl

section Chart
variable {B : Type} [CommRing B] [Algebra A S] (M : Submonoid A) [IsLocalization M S]
  (b : R →+* B) (j : B →+* A) (s : R →+* S) (q : S →+* D)

/-- Restriction to an affine chart is bijective. The base chart may also
shrink: only the epimorphism property of its coordinate map is needed. -/
def chartEquiv (hb : ∀ f g : B →+* DualNumber D, f.comp b = g.comp b → f = g)
    (hs : (algebraMap A S).comp (j.comp b) = s) :
    Space s q ≃ₗ[D] Space j (q.comp (algebraMap A S)) := by
  let r := algebraMap A S
  let F : Space s q →ₗ[D] Space j (q.comp r) := {
    toFun v := ofDual ((dualHom v).comp r) rfl (by
      apply hb
      change (dualHom v).comp (r.comp (j.comp b)) = (Dual.base D).comp (q.comp (r.comp (j.comp b)))
      rw [show r.comp (j.comp b) = s from hs, dualHom_base])
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine LinearEquiv.ofBijective F ⟨fun v w h => ?_, fun v => ?_⟩
  · apply dualHom_injective
    apply IsLocalization.ringHom_ext M
    exact RingHom.ext fun x => TrivSqZeroExt.ext rfl (congrFun (congrArg Subtype.val h) x)
  · have hu (x : M) : IsUnit (dualHom v x) :=
      isUnit_iff_isUnit_fst.mpr ((IsLocalization.map_units S x).map q)
    let g : S →+* DualNumber D := IsLocalization.lift hu
    have hg : g.comp r = dualHom v := RingHom.ext (IsLocalization.lift_eq hu)
    have hp : (Dual.reduce D).comp g = q := by
      apply IsLocalization.ringHom_ext M
      rw [RingHom.comp_assoc, show g.comp (algebraMap A S) = dualHom v from hg]
      rfl
    have hi : g.comp s = (Dual.base D).comp (q.comp s) := by
      rw [← hs, ← RingHom.comp_assoc, show g.comp (algebraMap A S) = dualHom v from hg,
        ← RingHom.comp_assoc, dualHom_base]
      rfl
    exact ⟨ofDual g hp hi, Subtype.ext (funext fun x =>
      congrArg TrivSqZeroExt.snd (RingHom.congr_fun hg x))⟩

end Chart

section Kaehler
variable (R A D) [Algebra R A] [Algebra A D]

/-- The usual description by linear forms on the Kähler module. -/
def kaehlerEquiv : (Ω[A⁄R] →ₗ[A] D) ≃ₗ[D] Space (algebraMap R A) (algebraMap A D) := by
  letI : Algebra R D := ((algebraMap A D).comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq' rfl
  let F : (Ω[A⁄R] →ₗ[A] D) →ₗ[D] Space (algebraMap R A) (algebraMap A D) := {
    toFun f := ⟨fun x => f (KaehlerDifferential.D R A x),
      fun x y => by simp only [map_add],
      fun x y => by simp only [Derivation.leibniz, map_add, map_smul, Algebra.smul_def],
      fun r => by simp only [Derivation.map_algebraMap, map_zero]⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine LinearEquiv.ofBijective F ⟨fun f g h => ?_, fun v => ?_⟩
  · apply Derivation.liftKaehlerDifferential_unique
    exact Derivation.ext fun x => congrFun (congrArg Subtype.val h) x
  · let d : Derivation R A D := Derivation.mk' {
      toFun := v.val
      map_add' := v.property.1
      map_smul' r a := by
        rw [Algebra.smul_def, v.property.2.1, v.property.2.2, mul_zero, add_zero]
        rfl } (fun x y => by
          rw [Algebra.smul_def, Algebra.smul_def]
          exact v.property.2.1 x y)
    exact ⟨d.liftKaehlerDifferential, Subtype.ext (funext fun x =>
      d.liftKaehlerDifferential_comp_D x)⟩

/-- The cotangent fiber, dualized over the actual field of definition. -/
def dualEquiv : Module.Dual D (D ⊗[A] Ω[A⁄R]) ≃ₗ[D] Space (algebraMap R A) (algebraMap A D) :=
  (LinearMap.liftBaseChangeEquiv D).symm.trans (kaehlerEquiv R A D)

end Kaehler

theorem finite (hi : i.EssFiniteType) (p : A →+* D) : FiniteDimensional D (Space i p) := by
  let := i.toAlgebra
  let := p.toAlgebra
  have : Algebra.EssFiniteType R A := hi
  exact Module.Finite.equiv (dualEquiv R A D)

theorem finrank_smooth {n : ℕ} (hi : RingHom.IsStandardSmoothOfRelativeDimension n i)
    (p : A →+* D) : Module.finrank D (Space i p) = n := by
  let := i.toAlgebra
  let := p.toAlgebra
  have := p.domain_nontrivial
  have := hi.toAlgebra n
  have : Algebra.IsStandardSmooth R A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  change Module.finrank D (Space (algebraMap R A) (algebraMap A D)) = n
  rw [← (kaehlerEquiv R A D).finrank_eq, Module.finrank_linearMap, Module.finrank_self, mul_one,
    Module.finrank, Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n,
    Cardinal.toNat_natCast]

section Change
variable (E) [Algebra D E]

theorem finrank_change (hi : i.EssFiniteType) (p : A →+* D) :
    Module.finrank E (Space i ((algebraMap D E).comp p)) = Module.finrank D (Space i p) := by
  let := i.toAlgebra
  let := p.toAlgebra
  let := ((algebraMap D E).comp p).toAlgebra
  have : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType R A := hi
  change Module.finrank E (Space (algebraMap R A) (algebraMap A E)) =
    Module.finrank D (Space (algebraMap R A) (algebraMap A D))
  rw [← (dualEquiv R A E).finrank_eq, ← (dualEquiv R A D).finrank_eq]
  unfold Module.Dual
  rw [Module.finrank_linearMap, Module.finrank_linearMap, Module.finrank_self, Module.finrank_self,
    ← (AlgebraTensorModule.cancelBaseChange A D E E Ω[A⁄R]).finrank_eq, Module.finrank_baseChange]

/-- Extend values, then extend linearly to the full tensor product. -/
def baseChange (i : R →+* A) (p : A →+* D) :
    E ⊗[D] (Space i p) →ₗ[E] Space i ((algebraMap D E).comp p) := by
  let F : Space i p →ₗ[D] Space i ((algebraMap D E).comp p) := {
    toFun v := ⟨fun x => algebraMap D E (v.val x), fun x y => by simp only [v.property.1, map_add],
      fun x y => by simp only [v.property.2.1, map_add, map_mul, RingHom.comp_apply],
      fun r => by simp only [v.property.2.2, map_zero]⟩
    map_add' v w := Subtype.ext (funext fun x => map_add (algebraMap D E) (v.val x) (w.val x))
    map_smul' c v := by
      apply Subtype.ext
      funext x
      change algebraMap D E (c * v.val x) = c • algebraMap D E (v.val x)
      rw [map_mul, Algebra.smul_def] }
  exact F.liftBaseChange E

@[simp] lemma baseChange_tmul (c : E) (v : Space i p) (a : A) :
    (baseChange E i p (c ⊗ₜ[D] v)).val a = c * algebraMap D E (v.val a) := rfl

/-- Coordinate functionals on `E` separate tensor vectors, even for an
infinite extension and without finiteness of `A`. -/
theorem baseChange_injective (i : R →+* A) (p : A →+* D) :
    Function.Injective (baseChange E i p) := by
  let B := Module.Basis.ofVectorSpace D E
  let F := TensorProduct.equivFinsuppOfBasisLeft (N := ↥(Space i p)) B
  have he (w : E ⊗[D] (Space i p)) (k) (a : A) :
      (F w k).val a = B.coord k ((baseChange E i p w).val a) := by
    induction w using TensorProduct.inductionOn with
    | tmul c v =>
      rw [baseChange_tmul, mul_comm, ← Algebra.smul_def, map_smul, Module.Basis.coord_apply]
      rw [show F (c ⊗ₜ[D] v) k = B.repr c k • v from
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply B c v k]
      exact mul_comm _ _
    | add x y hx hy =>
      rw [map_add, map_add, Finsupp.add_apply]
      change (F x k).val a + (F y k).val a = B.coord k (_ + _)
      rw [map_add, hx, hy]
  intro x y h
  apply F.injective
  exact Finsupp.ext fun k => Subtype.ext (funext fun a => by rw [he, he, h])

end Change

#print axioms chartEquiv
#print axioms finite
#print axioms finrank_smooth
#print axioms finrank_change
#print axioms baseChange_injective
end TorsionFields.Geometry.TangentMatrix
