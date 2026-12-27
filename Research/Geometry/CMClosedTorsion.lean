import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantProjectiveMatrices

/-! Torsion density on abelian schemes over algebraically closed fields.
The reduced closure of a divisible subgroup is again an abelian scheme. A single
full count at a nontrivial invertible level then forces density of the entire
tower at that level. No projective embedding is required. -/

noncomputable section
namespace TorsionFields.Geometry.CMModel
open AlgebraicGeometry CategoryTheory MonoidalCategory New New.WeakNeron
  New.WeakNeron.ProperTorsion New.WeakNeron.ProperTorsion.RationalPoint
open scoped CategoryTheory.Obj CategoryTheory.MonObj
set_option maxHeartbeats 1000000

variable {k : Type} [Field k] [IsAlgClosed k]

/-- The Zariski topology need only make multiplication separately continuous. -/
private def subgroupClosure {G : Type} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [ContinuousInv G] (H : Subgroup G) : Subgroup G where
  carrier := closure (H : Set G)
  one_mem' := subset_closure H.one_mem
  inv_mem' := fun hx => map_mem_closure continuous_inv hx fun _ h => H.inv_mem h
  mul_mem' := by
    intro x y hx hy
    have h : (fun z => x * z) '' (H : Set G) ⊆ closure (H : Set G) := by
      rintro _ ⟨z, hz, rfl⟩
      exact map_mem_closure (f := fun t => t * z) (continuous_mul_const z) hx
        fun _ h => H.mul_mem h hz
    exact closure_minimal (Set.image_subset_iff.mp h)
      (isClosed_closure.preimage (continuous_const_mul x)) hy

/-- The reduced closure of a divisible subgroup of the rational points of a proper
commutative group scheme is an abelian scheme, with its given inclusion. -/
theorem exists_abelian_closure_of_divisible {A : Over (Spec (.of k))} [AddObj A]
    [IsProper A.hom] (H : AddSubgroup (𝟙_ _ ⟶ A))
    (divisible : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ H, ∃ y ∈ H, n • y = x) :
    ∃ (B : Over (Spec (.of k))) (_ : IsAbelianScheme B) (i : B ⟶ A),
      IsAdditive i ∧ IsClosedImmersion i.left ∧
      Set.range i.left = closure (pt '' (H : Set (𝟙_ _ ⟶ A))) := by
  let := multiplicativeGroup A
  have : IsCommMonObj A := ⟨IsCommAddMonObj.add_comm A⟩
  let C : Subgroup (𝟙_ _ ⟶ A) :=
    { carrier := H, one_mem' := H.zero_mem, mul_mem' := H.add_mem, inv_mem' := H.neg_mem }
  let := zariski A
  have := RationalPoint.separatelyContinuousMul A
  have := RationalPoint.continuousInv A
  obtain ⟨B, _, i, hi, hci, hsm, hr⟩ := exists_smooth_closed_subgroup k A inferInstance
    (subgroupClosure C) (closure (pt '' (H : Set (𝟙_ _ ⟶ A)))) isClosed_closure (fun x => by
      rw [range_left_subset_iff]
      exact closure_induced (f := pt) (s := (C : Set (𝟙_ _ ⟶ A))))
  have : Mono i := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.left))
  have : IsCommMonObj B := isCommMonObj_of_mono i
  let := TorsionDegree.additiveGroup B
  have hi' : IsAdditive i := ⟨IsMonHom.one_hom i, IsMonHom.mul_hom i⟩
  have : IsProper B.hom := by rw [← Over.w i]; infer_instance
  -- The closed image of [n] on B contains H, hence the whole closure.
  have surj (n : ℕ) (hn : n ≠ 0) : Surjective (n • 𝟙 B).left := by
    let f := (n • 𝟙 B) ≫ i
    have : IsProper (f.left ≫ A.hom) := by rw [Over.w f]; infer_instance
    have : IsProper f.left := IsProper.of_comp f.left A.hom
    have hsub : Set.range i.left ⊆ Set.range f.left := by
      rw [hr]
      refine closure_minimal ?_ f.left.isClosedMap.isClosed_range
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := divisible n hn x hx
      obtain ⟨z, hz⟩ : pt y ∈ Set.range i.left := by rw [hr]; exact subset_closure ⟨y, hy, rfl⟩
      have hf : f = i ≫ (n • 𝟙 A) := by
        unfold f
        rw [nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id]
      refine ⟨z, ?_⟩
      rw [hf, Over.comp_left, Scheme.Hom.comp_apply, hz, ← pt_comp, comp_nsmul, Category.comp_id]
    refine ⟨fun z => ?_⟩
    obtain ⟨y, hy⟩ := hsub ⟨z, rfl⟩
    exact ⟨y, i.left.isEmbedding.injective hy⟩
  exact ⟨B, { nsmul_surjective := surj }, i, hi', hci, hr⟩

variable {A : Over (Spec (.of k))} [IsAbelianScheme A] {g m : ℕ}

/-- A divisible subgroup containing all the points of one full invertible level
is Zariski dense. The proof compares that level with the torsion bound for the
closure, then uses the dimension criterion for a closed immersion. -/
theorem dense_of_divisible_of_torsion (dim : SmoothOfRelativeDimension g A.hom)
    (H : AddSubgroup (𝟙_ _ ⟶ A))
    (divisible : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ H, ∃ y ∈ H, n • y = x)
    (hm : 1 < m) (unit : (m : k) ≠ 0)
    (card : Nat.card {x : 𝟙_ _ ⟶ A // m • x = 0} = m ^ (2 * g))
    (contains : ∀ x : 𝟙_ _ ⟶ A, m • x = 0 → x ∈ H) :
    Dense (pt '' (H : Set (𝟙_ _ ⟶ A))) := by
  obtain ⟨B, _, i, hi, hci, hr⟩ := exists_abelian_closure_of_divisible H divisible
  have : Mono i := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.left))
  have : IsIntegral B.left := IsAbelianScheme.isIntegral_over_field B
  have : IsIntegral A.left := IsAbelianScheme.isIntegral_over_field A
  obtain ⟨b, hb⟩ := exists_dim_of_preconnected B.hom (pt (0 : 𝟙_ _ ⟶ B))
  let T := {x : 𝟙_ _ ⟶ A // m • x = 0}
  have fin : Finite T := (Nat.card_pos_iff.mp (card.symm ▸ pow_pos (by omega : 0 < m) (2 * g))).2
  let := Fintype.ofFinite T
  have lift (x : T) : ∃ y : 𝟙_ _ ⟶ B, y ≫ i = x.val := by
    have hx : pt x.val ∈ i.left '' Set.univ := by
      rw [Set.image_univ, hr]
      exact subset_closure ⟨x.val, contains x.val x.property, rfl⟩
    obtain ⟨y, -, hy⟩ := (pt_mem_image_iff i isClosed_univ _).mp hx
    exact ⟨y, hy⟩
  choose l hl using lift
  let e : T ↪ (𝟙_ _ ⟶ B) := ⟨l, fun x y h => Subtype.ext (by rw [← hl, ← hl, h])⟩
  let := multiplicativeGroup B
  have sm : SmConn B := ⟨⟨IsCommAddMonObj.add_comm B⟩, hb.smooth, inferInstance,
    inferInstance, inferInstance⟩
  have bound := TorsionPolarization.abelianTorsionDegree k B sm inferInstance b hb m unit
    (Finset.univ.map e) (by
      intro y hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hy
      rw [point_pow_eq_nsmul]
      change m • l x = 0
      rw [← cancel_mono i, nsmul_comp, hl, AddMonObj.zero_comp, x.property])
  rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card, card,
    Nat.pow_le_pow_iff_right hm] at bound
  have : IsIso i.left := isIso_of_dim_le i.left A.hom dim (by rw [Over.w]; exact hb :
    SmoothOfRelativeDimension b (i.left ≫ A.hom)) (by omega)
  rw [dense_iff_closure_eq, ← hr]
  exact Set.range_eq_univ.mpr i.left.surjective

/-- Every primary component of the group of rational points is divisible. -/
theorem power_torsion_divisible (A : Over (Spec (.of k))) [IsAbelianScheme A] (m : ℕ)
    (n : ℕ) (hn : n ≠ 0) (x : 𝟙_ _ ⟶ A) (hx : x ∈ AddCommGroup.primaryComponent _ m) :
    ∃ y ∈ AddCommGroup.primaryComponent (𝟙_ _ ⟶ A) m, n • y = x := by
  induction n using Nat.recOnMul generalizing x with
  | zero => exact (hn rfl).elim
  | one => exact ⟨x, hx, one_smul _ _⟩
  | prime q hq =>
    obtain ⟨r, hr⟩ := AddCommGroup.mem_primaryComponent.mp hx
    by_cases h : q ∣ m
    · have : Surjective (q • 𝟙 A).left := IsAbelianScheme.nsmul_surjective q hn
      obtain ⟨y, hy⟩ := exists_comp_eq_of_surjective A (q • 𝟙 A) x
      rw [comp_nsmul, Category.comp_id] at hy
      refine ⟨y, AddCommGroup.mem_primaryComponent.mpr ⟨r + 1, ?_⟩, hy⟩
      obtain ⟨d, hd⟩ := h
      have hmy : m • y = d • x := by rw [hd, mul_comm, mul_smul, hy]
      rw [pow_succ, mul_smul, hmy, smul_comm, hr, smul_zero]
    · have hc := (hq.coprime_iff_not_dvd.mpr h).pow_right r
      obtain ⟨a, ha⟩ := exists_nsmul_eq_self_of_coprime
        (hc.coprime_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hr))
      exact ⟨a • x, AddSubgroup.nsmul_mem _ hx a, by rw [smul_comm, ha]⟩
  | mul a b ia ib =>
    obtain ⟨z, hz, rfl⟩ := ia (left_ne_zero_of_mul hn) x hx
    obtain ⟨y, hy, rfl⟩ := ib (right_ne_zero_of_mul hn) z hz
    exact ⟨y, hy, mul_smul a b y⟩

/-- Density of the `m`-power tower needs the full point count only at `m` itself. -/
theorem dense_power_torsion (dim : SmoothOfRelativeDimension g A.hom) (hm : 1 < m)
    (unit : (m : k) ≠ 0) (card : Nat.card {x : 𝟙_ _ ⟶ A // m • x = 0} = m ^ (2 * g)) :
    Dense (pt '' {x : 𝟙_ _ ⟶ A | ∃ r : ℕ, m ^ r • x = 0}) := by
  have h := dense_of_divisible_of_torsion dim (AddCommGroup.primaryComponent _ m)
    (power_torsion_divisible A m) hm unit card (fun x hx =>
      AddCommGroup.mem_primaryComponent.mpr ⟨1, by simpa using hx⟩)
  exact h.mono (Set.image_mono fun _ hx => AddCommGroup.mem_primaryComponent.mp hx)

/-- Prime-to-characteristic torsion stays dense after excluding all primes dividing `N`. -/
theorem dense_torsion_coprime (dim : SmoothOfRelativeDimension g A.hom)
    (card : ∀ n : ℕ, (n : k) ≠ 0 → Nat.card {x : 𝟙_ _ ⟶ A // n • x = 0} = n ^ (2 * g))
    {N : ℕ} (hN : N ≠ 0) :
    Dense (pt '' {x : 𝟙_ _ ⟶ A | ∃ n : ℕ, (n : k) ≠ 0 ∧ n.Coprime N ∧ n • x = 0}) := by
  obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes (max N (ringChar k) + 1)
  have h : (q : k) ≠ 0 := fun h => by have := CharP.ringChar_of_prime_eq_zero prime h; omega
  have cop := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hN)
    (by omega : N < q))
  refine (dense_power_torsion dim prime.one_lt h (card q h)).mono (Set.image_mono ?_)
  rintro x ⟨r, hr⟩
  exact ⟨q ^ r, by rw [Nat.cast_pow]; exact pow_ne_zero r h, cop.pow_left r, hr⟩

/-- Prime-to-characteristic torsion is Zariski dense. -/
theorem dense_prime_to_char_torsion (dim : SmoothOfRelativeDimension g A.hom)
    (card : ∀ n : ℕ, (n : k) ≠ 0 → Nat.card {x : 𝟙_ _ ⟶ A // n • x = 0} = n ^ (2 * g)) :
    Dense (pt '' {x : 𝟙_ _ ⟶ A | ∃ n : ℕ, (n : k) ≠ 0 ∧ n • x = 0}) := by
  simpa using dense_torsion_coprime dim card (N := 1) one_ne_zero

/-- The condition may also be imposed on the exact order, without excluding
the residue characteristic separately. -/
theorem dense_torsion_order_coprime (dim : SmoothOfRelativeDimension g A.hom)
    (card : ∀ n : ℕ, (n : k) ≠ 0 → Nat.card {x : 𝟙_ _ ⟶ A // n • x = 0} = n ^ (2 * g))
    {N : ℕ} (hN : N ≠ 0) :
    Dense (pt '' {x : 𝟙_ _ ⟶ A | IsOfFinAddOrder x ∧ (addOrderOf x).Coprime N}) := by
  refine (dense_torsion_coprime dim card hN).mono (Set.image_mono ?_)
  rintro x ⟨n, hn, cop, hx⟩
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => hn (by rw [e, Nat.cast_zero])
  exact ⟨isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, pos, hx⟩,
    cop.coprime_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero hx)⟩

#print axioms exists_abelian_closure_of_divisible
#print axioms dense_power_torsion
#print axioms dense_torsion_coprime
#print axioms dense_prime_to_char_torsion
#print axioms dense_torsion_order_coprime
end TorsionFields.Geometry.CMModel
