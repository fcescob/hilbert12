import Universal.Grid
import Universal.PhaseOrbit

/-! From small representatives of the primitive slots to one literal term of the
same level. Only zero frequencies are used as padding. -/

noncomputable section
namespace TorsionFields
open Filter Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] [Algebra K ℂ] {x : K}

lemma prim_power {m : ℕ} [NeZero m] (v : (ZMod m)ˣ) :
    (principal m ^ v.val.val)^m = 1 := by
  rw [pow_right_comm, (principal_primitive m).pow_eq_one, one_pow]

lemma eval_cyc (U : Polynomial K) {m : ℕ} [NeZero m] (σ : Gal(ℂ/K)) (v : (ZMod m)ˣ) :
    σ (U.eval₂ (algebraMap K ℂ) (principal m ^ v.val.val)) =
      U.eval₂ (algebraMap K ℂ) (principal m ^ (cyc m σ.toRingEquiv * v).val.val) := by
  change σ.toRingEquiv.toRingHom _ = _
  rw [hom_eval₂]
  have he : σ.toRingEquiv.toRingHom.comp (algebraMap K ℂ) = algebraMap K ℂ :=
    RingHom.ext fun a => σ.commutes a
  rw [he]
  exact congrArg (U.eval₂ (algebraMap K ℂ)) (cyc_pow σ.toRingEquiv
    (principal_primitive m).pow_eq_one v.val)

/-- Root adjustment is allowed over the entire torus. It changes no orbit label. -/
theorem slot_letter {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (U : Polynomial K) (hU : Scalable x m U) (r : (ZMod m)ˣ → ℂ)
    (hr : ∀ v, r v ^ m = U.eval₂ (algebraMap K ℂ) (principal m ^ v.val.val))
    (hadj : Represented x m U)
    (hx : ‖algebraMap K ℂ x‖ < 1) :
    ∀ᶠ k in atTop, ∃ a : Letter k, ∀ σ : Gal(ℂ/K),
      phaseOf r σ.toRingEquiv = a.1.phase (algebraMap K ℂ x) σ.toRingEquiv ^ a.2.val := by
  filter_upwards [hadj] with k hk
  obtain ⟨p,hp,V,hV⟩ := hk
  subst m
  refine ⟨⟨p,1⟩,fun σ => ?_⟩
  let t (v : (ZMod p.m)ˣ) := V.eval₂ (algebraMap K ℂ) (principal p.m ^ v.val.val)
  have hne (v) : r v ≠ 0 := by
    have h := (hU (algebraMap K ℂ) _ (prim_power v)).1
    rw [← hr] at h
    exact fun h0 => h (by rw [h0,zero_pow (NeZero.ne p.m)])
  have had (v) : p.root (algebraMap K ℂ x) 1 v ^ p.m = r v ^ p.m * t v ^ p.m := by
    rw [p.root_pow hx,Block.arg,hV _ (prim_power v),hr]
  have ht (v) : t v ≠ 0 := by
    intro h0
    have h := had v
    rw [h0,zero_pow (NeZero.ne p.m),mul_zero] at h
    exact pow_ne_zero p.m (Complex.exp_ne_zero _) h
  change _ = p.phase _ _ ^ (1 : ZMod p.m).val
  rw [(ZMod.val_eq_one (by omega : 1 < p.m) 1).mpr rfl,pow_one]
  exact (phaseOf_change_mul hne ht had σ.toRingEquiv (eval_cyc V σ)).symm

/-- All the factors are available simultaneously, including the dyadic correction. -/
theorem occurs_of_supplied {χ : Gal(ℂ/K) → ℂ} (h : Supplied x χ)
    (hrep : ∀ (m : ℕ), 2 ≤ m → ∀ U, Scalable x m U → Represented x m U)
    (hx : ‖algebraMap K ℂ x‖ < 1) :
    ∀ᶠ k in atTop, Occurs x k χ := by
  obtain ⟨e,n,s,he⟩ := h
  have hall' : ∀ᶠ k in atTop, ∀ j, ∃ a : Letter k, ∀ σ : Gal(ℂ/K),
      phaseOf (s j).r σ.toRingEquiv = a.1.phase (algebraMap K ℂ x) σ.toRingEquiv ^ a.2.val := by
    apply eventually_all.mpr
    intro j
    exact slot_letter (s j).lo (s j).U (s j).admissible (s j).r (s j).pow
      (hrep _ (s j).lo _ (s j).admissible) hx
  filter_upwards [hall',eventually_ge_atTop n,eventually_ge_atTop 2] with k hk hn h2
  choose a ha using hk
  let extend : Fin k → Letter k := fun i =>
    if hi : i.val < n then a ⟨i.val,hi⟩ else ⟨zeroBlock h2,0⟩
  refine ⟨(e,extend),fun σ => ?_⟩
  rw [he,mode]
  congr 1
  let value := fun a : Letter k => a.1.phase (algebraMap K ℂ x) σ.toRingEquiv ^ a.2.val
  refine Fintype.prod_of_injective (Fin.castLE hn) (Fin.castLE_injective hn) _ _ ?_ ?_
  · intro j hj
    have hj' : ¬ j.val < n := fun h0 => hj ⟨⟨j.val,h0⟩,rfl⟩
    change value (extend j) = 1
    rw [show extend j = ⟨zeroBlock h2,0⟩ from dite_eq_right hj']
    simp [value]
  · intro i
    change _ = value (extend (Fin.castLE hn i))
    rw [show extend (Fin.castLE hn i) = a i from dite_eq_left i.isLt]
    exact ha i σ

end TorsionFields
