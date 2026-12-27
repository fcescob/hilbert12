import Research.Direct

/-! Simultaneous trace compatibility. Projection to *any* other finite
abelian field keeps precisely the packets of the intersection. -/
noncomputable section
namespace TorsionFields.RayWave
open scoped Classical IsMulCommutative Packet BigOperators
open Finset IntermediateField Complex

section Averages
variable {K : Type} [Field K] [Algebra K ℂ] (M : IntermediateField K ℂ)
  {G : Type} [Group G] [Fintype G] (r : Gal(ℂ/K) →* G)

/-- The trace is an average over the image of the fixing subgroup, even
when `M` is not contained in the field of the finite quotient. -/
lemma trace_mean {z : ℂ} (hz : IsAlgebraic K z) (f : G → ℂ) (hf : ∀ σ, σ z = f (r σ)) :
    (tracePoint M z : ℂ) = 𝔼 h : M.fixingSubgroup.map r, f h.val := by
  obtain ⟨ι,_,_,τ,hτ,he⟩ := tracePoint_average M hz
  let H := M.fixingSubgroup.map r
  let b (i : ι) : H := ⟨r (τ i),τ i,(M.mem_fixingSubgroup_iff _).mpr (hτ i),rfl⟩
  have heq (h : H) : (tracePoint M z : ℂ) = 𝔼 i, f (h.val * (b i).val) := by
    obtain ⟨t,ht,he'⟩ := h.property
    have hfix := ((M.mem_fixingSubgroup_iff t).mp ht _ (tracePoint M z).property).symm
    refine hfix.trans ?_
    rw [he,Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast,
      Fintype.expect_eq_sum_div_card]
    refine congrArg (· / _) (sum_congr rfl fun i _ => ?_)
    rw [← he']
    exact (hf (t * τ i)).trans (by rw [map_mul])
  calc
    _ = 𝔼 h : H, 𝔼 i, f (h.val * (b i).val) :=
      (Fintype.expect_const _).symm.trans (expect_congr rfl fun h _ => heq h)
    _ = _ := by
      rw [expect_comm]
      refine Eq.trans ?_ (Fintype.expect_const (ι := ι) _)
      exact expect_congr rfl fun i _ => Fintype.expect_equiv (Equiv.mulRight (b i)) _ _ (fun _ => rfl)

private lemma power_survives {d : ℕ} [NeZero d] {u : ℂ} (hu : u^d = 1) (h : u ≠ 1)
    (a : (ZMod d)ˣ) : u ^ a.val.val ≠ 1 := by
  intro he
  have hm : a.val.val * a⁻¹.val.val ≡ 1 [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,Nat.cast_one,Units.mul_inv]
  apply h
  exact (pow_one u).symm.trans ((pow_eq_pow_of_modEq hm hu).symm.trans
    (by rw [pow_mul,he,one_pow]))

private lemma mean_vanish (H : Subgroup G) (χ : G →* ℂ) (c : ℂ)
    (u : H) (hu : χ u.val ≠ 1) : (𝔼 h : H, χ h.val * c) = 0 := by
  by_contra hn
  apply hu
  apply (mul_eq_right₀ hn).mp
  rw [mul_expect]
  refine Fintype.expect_equiv (Equiv.mulLeft u) _ _ fun h => ?_
  rw [Equiv.coe_mulLeft,Subgroup.coe_mul,map_mul,mul_assoc]

end Averages

namespace Code
variable (C : Code) {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  (hx : Good x) (L M : IntermediateField K ℂ)
  [FiniteDimensional K L] [IsAbelianGalois K L] [FiniteDimensional K M] [IsAbelianGalois K M]

/-- An individual packet either survives *intact* or disappears. The
restriction to unit powers is essential here. -/
lemma mean_packet (i : ℕ) (hi : i ∈ C.support hx L) (σ : Gal(ℂ/K)) :
    (𝔼 h : M.fixingSubgroup.map (AlgEquiv.restrictNormalHom L : Gal(ℂ/K) →* Gal(L/K)),
      (C.packet i).value (algebraMap K ℂ x) (C.phases hx L (h.val * σ.restrictNormal L) i)) =
    if i ∈ C.support hx M then
      (C.packet i).value (algebraMap K ℂ x) (C.phases hx M (σ.restrictNormal M) i) else 0 := by
  let H := M.fixingSubgroup.map (AlgEquiv.restrictNormalHom L : Gal(ℂ/K) →* Gal(L/K))
  split
  next hm =>
    refine Eq.trans ?_ (Fintype.expect_const (ι := H) _)
    refine expect_congr rfl fun h _ => congrArg ((C.packet i).value _) (rootsOfUnity.coe_injective ?_)
    change C.frequency hx L i (h.val * σ.restrictNormal L) = C.frequency hx M i (σ.restrictNormal M)
    obtain ⟨τ,hτ,he⟩ := h.property
    rw [← he,map_mul,← C.freq_reads hx L i hi σ,← C.freq_reads hx M i hm σ]
    have ht := MonoidHom.mem_ker.mp (((C.support_iff hx M i).mp hm).2 hτ)
    change C.frequency hx L i (τ.restrictNormal L) * _ = _
    rw [← C.freq_reads hx L i hi τ,ht,one_mul]
  next hm =>
    have hk : ¬ M.fixingSubgroup ≤ (C.modeAt hx i).ker := fun hk =>
      hm ((C.support_iff hx M i).mpr ⟨((C.support_iff hx L i).mp hi).1,hk⟩)
    obtain ⟨τ,hτ,hn⟩ := Set.not_subset.mp hk
    let u : H := ⟨τ.restrictNormal L,τ,hτ,rfl⟩
    have hu : C.frequency hx L i u.val ≠ 1 := by
      rw [show u.val = τ.restrictNormal L from rfl,← C.freq_reads hx L i hi τ]
      exact hn
    unfold Packet.value
    rw [expect_sum_comm]
    refine sum_eq_zero fun a _ => ?_
    let χ := C.frequency hx L i ^ a.val.val
    let c := χ (σ.restrictNormal L)
    have he : χ u.val ≠ 1 := power_survives (C.freq_pow hx L i u.val) hu a
    rw [← mul_expect]
    apply mul_eq_zero_of_right
    refine Eq.trans ?_ (mean_vanish H χ c u he)
    exact expect_congr rfl fun h _ => map_mul χ h.val (σ.restrictNormal L)

/-- The intersection formula before identifying the set of packets. -/
theorem trace_overlap (σ : Gal(ℂ/K)) :
    (tracePoint M (C.value hx L (σ.restrictNormal L)) : ℂ) =
    C.sample (algebraMap K ℂ x) (C.support hx L ∩ C.support hx M)
      (C.phases hx M (σ.restrictNormal M)) := by
  rw [trace_mean M (AlgEquiv.restrictNormalHom L) (C.value_algebraic hx L _)
    (fun g => C.value hx L (g * σ.restrictNormal L)) (fun τ => C.value_action hx L τ _)]
  unfold value sample
  rw [expect_sum_comm,← filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_expect,C.mean_packet hx L M i hi,mul_ite,mul_zero]

/-- No rescaling, no choice of new representatives, and no loss of normality. -/
theorem trace_compatible (hle : M ≤ L) (σ : Gal(ℂ/K)) :
    (tracePoint M (C.value hx L (σ.restrictNormal L)) : ℂ) = C.value hx M (σ.restrictNormal M) := by
  rw [trace_overlap,inter_eq_right.mpr (C.support_mono hx L M hle)]; rfl

lemma packet_mem {i : ℕ} (hi : i ∈ C.support hx L) :
    (C.packet i).value (algebraMap K ℂ x) 1 ∈ L := by
  apply (mem_iff_fixingSubgroup_complex L ((C.packet i).value_integral x hx.2.1 1).isAlgebraic).mpr
  intro τ hτ
  apply (C.packet i).value_action x hx.2.1 τ
  change (1:ℂ) = 1 * C.modeAt hx i τ
  rw [MonoidHom.mem_ker.mp (((C.support_iff hx L i).mp hi).2 hτ),mul_one]

lemma support_of_packet_mem (i : ℕ) (hi : i ∈ C.support hx L)
    (h : (C.packet i).value (algebraMap K ℂ x) 1 ∈ M) : i ∈ C.support hx M := by
  by_contra hn
  have he := C.mean_packet hx L M i hi 1
  rw [ite_eq_right hn] at he
  apply (C.packet i).value_one_ne_zero hx.2.1
  refine Eq.trans ?_ he
  refine (Fintype.expect_const _).symm.trans (expect_congr rfl fun g _ => ?_)
  obtain ⟨τ,hτ,hg⟩ := g.property
  have ht := (M.mem_fixingSubgroup_iff τ).mp hτ _ h
  refine ht.symm.trans ((C.packet i).value_action x hx.2.1 τ _ _ ?_)
  rw [← hg]
  let r : Gal(ℂ/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  change C.frequency hx L i (τ.restrictNormal L * r 1) = (1:ℂ) * C.modeAt hx i τ
  rw [map_one,mul_one,one_mul,C.freq_reads hx L i hi τ]

theorem support_le_iff : C.support hx M ⊆ C.support hx L ↔ M ≤ L := by
  refine ⟨fun h => ?_,C.support_mono hx L M⟩
  rw [← C.exactField hx M 1]
  apply adjoin_le_iff.mpr
  refine Set.singleton_subset_iff.mpr ?_
  rw [value_one,sample]
  exact L.sum_mem fun i hi => L.mul_mem (SubfieldClass.ratCast_mem L _) (C.packet_mem hx L (h hi))

section Meet
local instance meetFin : FiniteDimensional K ↥(L ⊓ M) :=
  FiniteDimensional.of_injective (inclusion (inf_le_left : L ⊓ M ≤ L)).toLinearMap
    (inclusion (inf_le_left : L ⊓ M ≤ L)).injective
local instance meetGal : IsAbelianGalois K ↥(L ⊓ M) :=
  IsAbelianGalois.of_algHom (inclusion (inf_le_left : L ⊓ M ≤ L))

theorem support_inter : C.support hx (L ⊓ M) = C.support hx L ∩ C.support hx M := by
  ext i
  rw [mem_inter]
  refine ⟨fun hi => ⟨C.support_mono hx L _ inf_le_left hi,
    C.support_mono hx M _ inf_le_right hi⟩,fun ⟨hi,hj⟩ => ?_⟩
  exact C.support_of_packet_mem hx L _ i hi ⟨C.packet_mem hx L hi,C.packet_mem hx M hj⟩

theorem trace_intersection (σ : Gal(ℂ/K)) :
    (tracePoint M (C.value hx L (σ.restrictNormal L)) : ℂ) =
      C.value hx (L ⊓ M) (σ.restrictNormal ↥(L ⊓ M)) := by
  rw [← C.trace_compatible hx M (L ⊓ M) inf_le_right σ,trace_overlap,trace_overlap,
    inter_eq_right.mpr (C.support_mono hx M (L ⊓ M) inf_le_right), C.support_inter hx L M]
  unfold sample
  refine sum_congr rfl fun i hi => ?_
  refine congrArg (_ * ·) (congrArg ((C.packet i).value _) (rootsOfUnity.coe_injective ?_))
  have hj : i ∈ C.support hx (L ⊓ M) := by rwa [C.support_inter hx L M]
  exact ((C.freq_reads hx M i (mem_inter.mp hi).2 σ).symm.trans
    (C.freq_reads hx (L ⊓ M) i hj σ))

end Meet
end Code
end TorsionFields.RayWave
