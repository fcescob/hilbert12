import Universal.CubicConductor
import Universal.CubicRayLabel
import Universal.FiveExtras
import Universal.FiveLower

/-! Section 9. There is no assumption here about PARI's output, the Python
calculation, a numerical approximation, or a modulus guessed from a database. -/
noncomputable section
namespace TorsionFields.Five
open IntermediateField NumberField Module Hilbert12
open scoped Classical

structure Example : Prop where
  quadratic : finrank ℚ K = 2
  generator : Good x
  designated : 0 < X₀.re ∧ X₀.re < 1
  other : ∀ v : K →+* ℝ, v sqrtThree < 0 → v x < -1
  prime : p.Prime
  grid : (∀ X T : ℂ,block.eval X T = X*T/16384) ∧ Fintype.card (Block 5) = 4060
  equation : minpoly ℚ w = cubic ∧ cubic.natDegree = 3 ∧ Irreducible cubic
  degree : finrank K L = 3 ∧ finrank ℚ L = 6
  cyclic : IsCyclic Gal(L/K)
  splitting : Polynomial.IsSplittingField ℚ L cubic
  absolute : Nonempty (Gal(L/ℚ) ≃* Equiv.Perm (Fin 3))
  generated : ℚ⟮A⟯ = L.restrictScalars ℚ ∧ K⟮A⟯ = L
  noncyclotomic : A ∉ KAb ℚ ∧ w ∉ KAb ℚ
  normal : CompletelyNormal L (⟨A,A_mem_L⟩ : L)
  determinant : (Matrix.of fun i j : ZMod 3 => shifted (i+j)).det = -(p:ℂ)/(u:ℂ)^2
  conductor_exact : (cft K).IsConductor L conductor
  ray_group : Nonempty (RayClass conductor ≃* Code) ∧ Nat.card (RayClass conductor) = (p-1)*3
  ray_generators : ∀ g : RayClass conductor, ∃ a b : ℕ,
    residueClass elmPlus ^ a * residueClass elmMinus ^ b = g
  arithmetic : ∀ g : RayClass conductor,
    (rayEquiv g).2.val.val = omega3 ^ (label finrank_L (Ray.label le_conductor g)).toAdd.val
  shifts : (label finrank_L (Ray.label le_conductor (residueClass elmPlus))).toAdd = 2 ∧
    (label finrank_L (Ray.label le_conductor (residueClass elmMinus))).toAdd = 1 ∧
    (label finrank_L (Ray.label le_conductor (residueClass elm13))).toAdd = 1 ∧
    (label finrank_L (Ray.label le_conductor (residueClass elm107))).toAdd = 0
  early : ∀ k, 2 ≤ k → k < 5 → B k X₀ 1 = 1 + Complex.I
  weight : W (principal 5) 5 = 25
  lower : (tracePoint L (principal 5) : ℂ) = -1/4 ∧ 0 < l (tracePoint L belowFive : ℂ)
  covered : Covered x L 5
  full : TraceConclusion L (F X₀ (principal 5))

theorem example_verified : Example where
  quadratic := finrank_K
  generator := good_x
  designated := ⟨X₀_re_pos,X₀_re_lt_one⟩
  other := x_conjugate_lt_neg_one
  prime := p_prime
  grid := ⟨block_eval,card_block_five⟩
  equation := ⟨minpoly_w,cubic_natDegree,cubic_irreducible⟩
  degree := ⟨finrank_L,finrank_L_rat⟩
  cyclic := inferInstance
  splitting := inferInstance
  absolute := gal_L_rat
  generated := ⟨adjoin_A_rat,adjoin_A⟩
  noncyclotomic := ⟨A_not_mem_KAb,w_not_mem_KAb⟩
  normal := completelyNormal_A
  determinant := det_shifted norm_X₀_lt_one block_eval scaled_one scaled_two u_ne_zero
  conductor_exact := conductor_exact
  ray_group := ⟨⟨rayEquiv⟩,card_rayClass⟩
  ray_generators := ray_generators
  arithmetic := rayEquiv_char le_conductor
  shifts := ⟨rayLabel_plus11 le_conductor,rayLabel_minus11 le_conductor,
    rayLabel_13 le_conductor,rayLabel_107 le_conductor⟩
  early := fun _ h h' => B_of_lt_five h h' X₀
  weight := W_principal_five
  lower := ⟨tracePoint_principal_five,l_tracePoint_belowFive_pos⟩
  covered := covered finrank_L
  full := full_trace

#print axioms example_verified
end TorsionFields.Five
