import Research.Geometry.ReturnConductor
import Research.Geometry.Tail
import Research.Geometry.ZeroDim
import Research.Geometry.OrderAffine

/-! For proper models, finite orbits are exactly Deligne--Ribet periodic
points. The tail ideal accounts for the noninvertible part of the operators;
the signed conductor accounts for the Galois action after that part. -/
noncomputable section
namespace TorsionFields.Geometry
open Hilbert12 AlgebraicGeometry IntermediateField NumberField
open scoped Classical nonZeroDivisors TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

omit [NumberField K] [Algebra K ℂ] in
private lemma cancel_coprime {u r e : Ideal (𝓞 K)} (hc : u ⊔ e = ⊤)
    (hd : u*r ≤ e) : r ≤ e := by
  have h : (u ⊔ e) * r ≤ e := by rw [Ideal.sup_mul]; exact sup_le hd Ideal.mul_le_left
  rwa [hc,Ideal.top_mul] at h

namespace Model
variable (Y : Model K)

/-- Comparisons at the primes away from `m` determine the full prime-to-`m`
action, without any properness hypothesis. -/
theorem act_away_of_compares {m : Modulus K} (E : IntermediateField K ℂ)
    [NumberField E] [FiniteDimensional K E] [IsGalois K E] (hle : E ≤ ray m) (Q : Y.Pt E)
    (hcmp : ∀ v : Place K, ¬m.finite ≤ v.asIdeal → Y.Compares Q v) (u : PrimeTo m) :
    Y.act (awayId u) Q = Y.change (Ray.label hle (idealClass m u)).toAlgHom Q := by
  refine primeTo_induction_on_prime (Q := fun a =>
    Y.act (awayId a) Q = Y.change (Ray.label hle (idealClass m a)).toAlgHom Q) u ?_ ?_
  · rw [map_one,map_one,Y.change_one]
    exact Y.act_one Q
  intro p a hp ha
  let v : Place K := ⟨p.val,hp,p.property.1⟩
  have hv : ¬m.finite ≤ v.asIdeal := fun e => hp.ne_top ((sup_eq_left.mpr e).symm.trans p.property.2)
  obtain ⟨w,hw⟩ := exists_place_above E v
  have hs : FrobAt v w (Ray.label hle (idealClass m p)) :=
    ⟨hw,(Ray.frobenius hle p hp w.asIdeal w.isPrime hw.over.symm).2⟩
  rw [map_mul,map_mul,show awayId (p*a) = primeId v * awayId a from rfl,Y.act_mul,
    hcmp v hv w _ hs,← Y.change_act,ha,Y.change_mul]

variable [IsProper Y.π]

/-- On a point returning at all primes away from `m`, every ideal prime to
`m` acts via the arithmetic Artin equivalence if its field is in the ray field. -/
theorem act_away {m : Modulus K} (E : IntermediateField K ℂ)
    [FiniteDimensional K E] [IsGalois K E] (hle : E ≤ ray m) (Q : Y.Pt E)
    (hret : ∀ v : Place K, ¬m.finite ≤ v.asIdeal → Y.Returns Q v) (u : PrimeTo m) :
    Y.act (awayId u) Q = Y.change (Ray.label hle (idealClass m u)).toAlgHom Q := by
  have : NumberField E := NumberField.of_module_finite K E
  exact Y.act_away_of_compares E hle Q (fun v hv => Y.compares_of_returns Q v (hret v hv)) u

private lemma conductor_bound {P : Y.Pt ℂ} (hd : Y.Defined P) (h : Y.FiniteOrbit P)
    {f : Modulus K} (hf : Y.pointField P ≤ ray f) (B : Id K)
    (hB : ∀ (d : Id K) (r : Ideal (𝓞 K)), B.val ∣ d.val * r →
      ∀ v : Place K, ¬r ≤ v.asIdeal → Y.Returns (Y.act d P) v)
    (d : Id K) (r : Modulus K) (he : B.val*f.finite = d.val*r.finite)
    (hs : f.realPlaces = r.realPlaces) : Y.pointField (Y.act d P) ≤ ray r := by
  let Q := Y.act d P
  have hQ : Y.Defined Q := Y.defined_act hd d
  have ho : Y.FiniteOrbit Q := Y.finiteOrbit_act h d
  have ha := Y.finiteOrbit_abelian Q hQ ho
  have ht : IsFiniteAbelian K (Y.pointField Q) :=
    ⟨(Y.defined_iff Q).mp hQ,ha.toIsGalois,fun _ _ => mul_comm' _ _⟩
  obtain ⟨e,hcond,_⟩ := (cft K).existsUnique_signedConductor _ ht
  have hdiv := (hcond f).mp ((Y.pointField_act_le d P).trans hf)
  refine (hcond r).mpr ⟨?_,hs ▸ hdiv.2⟩
  let t : Modulus K := ⟨B.val,nonZeroDivisors.coe_ne_zero B,f.realPlaces⟩
  obtain ⟨g,b,_,hb,_,u,hu⟩ := exists_gcd_decomposition t d
  change B.val = g.val * b.finite at hb
  have heq : b.finite * f.finite = u.val * r.finite := by
    apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero g)
    rw [← mul_assoc,← hb,he,← mul_assoc,hu]
    rfl
  have hcop : u.val ⊔ e.finite = ⊤ := by
    suffices u.val ∈ PrimeTo e from this.2
    apply mem_primeTo_iff_no_common_maximal.mpr
    refine ⟨u.property.1,fun J hJ heJ huJ => ?_⟩
    let v : Place K := ⟨J,hJ.isPrime,ne_bot_of_le_ne_bot u.property.1 huJ⟩
    have hbJ : ¬ b.finite ≤ J := fun hle => hJ.ne_top
      (top_unique ((u.property.2.symm.le).trans (sup_le huJ hle)))
    have hgd : B.val ∣ d.val * b.finite := by
      rw [hb,hu,Submonoid.coe_mul,mul_right_comm]
      exact dvd_mul_right _ _
    exact Y.conductor_avoids_return hQ ho hcond (hB d b.finite hgd v hbJ) heJ
  exact cancel_coprime hcop (heq.symm.le.trans (Ideal.mul_le_right.trans hdiv.1))

/-- An explicit modulus: the product of a tail ideal and any signed modulus
whose ray field contains the original point field. -/
theorem finiteOrbit_periodic {P : Y.Pt ℂ} (hd : Y.Defined P) (h : Y.FiniteOrbit P) :
    Y.Periodic P := by
  have := (Y.defined_iff _).mp hd
  have := Y.finiteOrbit_abelian P hd h
  obtain ⟨f,hf⟩ := Ray.cofinal (Y.pointField P)
  obtain ⟨B,hB⟩ := Y.tail_ideal hd h
  let m : Modulus K := ⟨B.val*f.finite,mul_ne_zero (nonZeroDivisors.coe_ne_zero B)
    f.finite_ne_bot,f.realPlaces⟩
  refine ⟨m,?_⟩
  rintro a b ⟨d,r,he,hs,u,w,rfl,rfl,hu⟩
  let E := Y.pointField (Y.act d P)
  have hE : FiniteDimensional K E := (Y.defined_iff _).mp (Y.defined_act hd d)
  have ha : IsAbelianGalois K E := Y.finiteOrbit_abelian _ (Y.defined_act hd d) (Y.finiteOrbit_act h d)
  have hle : E ≤ ray r := Y.conductor_bound hd h hf B hB d r he hs
  obtain ⟨Q,hQ⟩ := Y.descends_pointField (Y.act d P)
  have hret (v : Place K) (hv : ¬r.finite ≤ v.asIdeal) : Y.Returns Q v := by
    apply (Y.returns_change E.val Q v).mp
    rw [hQ]
    exact hB d r.finite (he ▸ dvd_mul_right _ f.finite) v hv
  rw [Y.act_mul,Y.act_mul,← hQ,← Y.change_act,← Y.change_act,
    Y.act_away E hle Q hret u,Y.act_away E hle Q hret w,hu]

theorem periodic_iff_finiteOrbit {P : Y.Pt ℂ} (hd : Y.Defined P) :
    Y.Periodic P ↔ Y.FiniteOrbit P := ⟨Y.periodic_finiteOrbit,Y.finiteOrbit_periodic hd⟩

/-- Both fields are defined from all local regular functions at the actual
scheme points. This equality does not assume smoothness or surjectivity. -/
theorem periodicField_eq_finiteField : Y.periodicField = Y.finiteField := by
  refine le_antisymm Y.periodicField_le_finiteField ((Y.fieldOf_le_iff _ _).mpr ?_)
  exact fun P hd ho => (Y.periodicField_le _).mp le_rfl P hd (Y.finiteOrbit_periodic hd ho)

end Model

/-- Complete classification in dimension zero, including extensions ramified
at finite places. -/
theorem zero_dimensional (L : IntermediateField K ℂ) :
    (∃ Y : Model K, IsProper Y.π ∧ Y.dim = 0 ∧ Y.periodicField = L) ↔
      FiniteDimensional K L ∧ IsAbelianGalois K L := by
  constructor
  · rintro ⟨Y,hp,hd,rfl⟩
    rw [Y.periodicField_eq_finiteField]
    exact ⟨Y.finiteDimensional_finiteField_of_dim_le_zero hd.le,Y.finiteField_abelian⟩
  · rintro ⟨hL,hA⟩
    obtain ⟨Y,hp,hd,he⟩ := exists_orderModel L
    exact ⟨Y,hp,hd,Y.periodicField_eq_finiteField.trans he⟩

#print axioms Model.periodic_iff_finiteOrbit
#print axioms Model.periodicField_eq_finiteField
#print axioms zero_dimensional
end TorsionFields.Geometry
