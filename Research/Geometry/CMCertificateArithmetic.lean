import Research.Geometry.CMCertificate

/-! Multiplicativity and change of representative for the return witness. -/
noncomputable section
namespace TorsionFields.Geometry.CMModel
open NumberField
open scoped Classical
variable {E : Type} [Field E] [NumberField E]
  {a c u : Eˣ} {x y z : FiniteIdeleGroup E} {h : ℕ} {b b' b'' : 𝓞 E}

lemma Certificate.mul (ha : Certificate h b x a) (hc : Certificate h b' y c)
    (hu : u.val ^ h * (b'' : E) = (b : E) * (b' : E)) :
    Certificate h b'' (x*y) (a*c/u) := by
  obtain ⟨d,r,s,t⟩ := ha
  obtain ⟨d',r',s',t'⟩ := hc
  refine ⟨d*d',?_,?_,t.mul t'⟩
  · rw [Units.val_div_eq_div_val,Units.val_mul,Units.val_mul,div_pow,mul_pow,
      div_eq_iff (pow_ne_zero _ u.ne_zero),r,r']
    calc
      _ = ((b : E) * (b' : E)) * (d.val * d'.val) := by ac_rfl
      _ = _ := by rw [← hu]; ac_rfl
  · rw [map_mul,map_mul,s,s',mul_pow]

lemma Certificate.change (ha : Certificate h b x a) (hu : Balanced u)
    (he : x * (IdeleGroup.principalIdele E u).2 = y * z)
    (hz : z ∈ FiniteIdeleGroup.integralSubgroup) : Certificate h b y (a*u) := by
  obtain ⟨d,r,s,t⟩ := ha
  have hz' : FiniteIdeleGroup.fractionalIdeal z = 1 := by
    change IdeleGroup.fractionalIdeal ((1,z) : IdeleGroup E) = 1
    rw [← MonoidHom.mem_ker,IdeleGroup.fractionalIdeal_ker]
    exact hz
  have he' := congrArg FiniteIdeleGroup.fractionalIdeal he
  rw [map_mul,map_mul,hz',mul_one] at he'
  have hp : FiniteIdeleGroup.fractionalIdeal (IdeleGroup.principalIdele E u).2 =
      toPrincipalIdeal (𝓞 E) E u := IdeleGroup.fractionalIdeal_principalIdele _
  refine ⟨d * u^h,?_,?_,t.mul (hu.pow _)⟩
  · rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,mul_pow,r,mul_assoc]
  · rw [map_mul,map_pow,s,← he',mul_pow,hp]

/-- The factor `u` may have denominators. Only the two resulting scalars
are reduced, never `u` itself. -/
lemma residueMod_change {r s : 𝓞 E} (hr : r ≠ 0) (hs : s ≠ 0)
    (hu : toUnit s hs = toUnit r hr * u)
    (he : x * (IdeleGroup.principalIdele E u).2 = y * z)
    (hx : Integral x) (hy : Integral y) (hz : Integral z) {n : ℕ} (hn : n ≠ 0)
    (hxn : residueMod x n hx hn = 1) (hzn : residueMod z n hz hn = 1) :
    residueMod y n hy hn * Ideal.Quotient.mk _ r = Ideal.Quotient.mk _ s := by
  have eq : y * (IdeleGroup.principalIdele E (toUnit r hr)).2 * z =
      x * (IdeleGroup.principalIdele E (toUnit s hs)).2 := by
    rw [hu,map_mul,Prod.snd_mul,← mul_assoc,mul_right_comm y,← he]; ac_rfl
  have hi : Integral (IdeleGroup.principalIdele E (toUnit r hr)).2 := .principal (a := r) rfl
  have hj : Integral (IdeleGroup.principalIdele E (toUnit s hs)).2 := .principal (a := s) rfl
  have hres : residueMod _ n ((hy.mul hi).mul hz) hn = residueMod _ n (hx.mul hj) hn := by
    apply residueMod_eq_of_eq_on_support
    intro w _
    rw [eq]
  rw [residueMod_mul (hy.mul hi) hz,residueMod_mul hy hi,residueMod_mul hx hj,hzn,hxn,one_mul,mul_one,
    residueMod_principal (u := toUnit r hr) (a := r) rfl,
    residueMod_principal (u := toUnit s hs) (a := s) rfl] at hres
  exact hres

#print axioms Certificate.mul
#print axioms Certificate.change
#print axioms residueMod_change
end TorsionFields.Geometry.CMModel
