import Research.Geometry.Anchor
import Research.Geometry.RecurringRowBase

/-! Moving ideals on a weighted tangent frame. The product of its denominators
works at every return block; away from the support of the reference tower the
moving operators themselves converge to the identity to first order. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry NumberField Hilbert12 Hilbert12.NyllBridge Filter DiagonalKernel
open scoped Classical Topology

variable {K D : Type} [Field K] [NumberField K] [Field D] [Algebra K D]
  {Y : Model K} {Z : Y.Pt D} {A : Level K → Id K}

/-- The total ideal character and the character on the return submonoid have
exactly the same limits when the ideals eventually return. -/
private lemma tendsto_onReturns_iff_total {F : Type*} (χ : Y.returnSubmonoid Z →* Dˣ)
    (f : D → F) (hr : ∀ᶠ n in atTop, Y.act (A n) Z = Z) {l : Filter F} :
    Tendsto (fun a => f (χ a).val) (Y.onReturns Z A) l ↔
    Tendsto (fun n => f ((IdealCharacter.ofSubmonoid χ).value (A n)).val) atTop l := by
  rw [tendsto_iff_forall_eventually_mem, tendsto_iff_forall_eventually_mem]
  constructor
  · intro h U hU
    filter_upwards [hr, (Y.eventually_onReturns_iff Z A _).mp (h U hU)] with n hn ht
    rw [IdealCharacter.ofSubmonoid_apply _ _ hn]
    exact ht hn
  · intro h U hU
    apply (Y.eventually_onReturns_iff Z A _).mpr
    filter_upwards [h U hU] with n hn hret
    rwa [IdealCharacter.ofSubmonoid_apply _ _ hret] at hn

variable [Algebra K ℂ] {P : Y.Pt ℂ} {i : D →ₐ[K] ℂ}
  {S T : Set (Row K)} {ℓ : Place ℚ} {u : IdeleGroup K} {v : Place K} {m : Modulus K}

/-- A single finite exceptional set of rational blocks works for every point
of the inverse tower, including its root. -/
theorem UnramifiedTower.eventually_returnsAbove (h : Y.UnramifiedTower P v m) :
    ∀ᶠ ℓ in cofinite, ∀ Q ∈ Y.tower P v, Y.ReturnsAbove Q ℓ := by
  let bad := (finiteExponents m).support.image (finitePlaceBelow (K := ℚ))
  filter_upwards [bad.eventually_cofinite_notMem] with ℓ hℓ Q hQ w hw
  refine h Q hQ w fun hm => hℓ ?_
  exact Finset.mem_image.mpr ⟨w, (mem_finiteExponents_support m w).mpr (Ideal.dvd_iff_le.mpr hm), hw⟩

private lemma onReturns_le_towerFilter
    (h : ∀ Q ∈ Y.tower P v, ∀ᶠ n in atTop, Y.act (A n) Q = Q) :
    Y.onReturns Z A ≤ Y.towerFilter P v (Y.returnSubmonoid Z) := by
  rintro U ⟨t, ht, hU⟩
  change ∀ᶠ a in Y.onReturns Z A, a ∈ U
  apply (Y.eventually_onReturns_iff Z A _).mpr
  filter_upwards [(eventually_all_finset t).mpr fun Q hQ => h Q (ht hQ)] with n hn hret
  exact hU ⟨_, hret⟩ hn

/-- A return at one place over the block already gives a finite orbit.
Local reciprocity then makes the moving ideals return to this point. -/
theorem ReturnsAbove.eventually_act_block [IsProper Y.π] (h : Y.ReturnsAbove P ℓ)
    (hu : u ∈ blockKernel S ℓ) (M : MovingIdeals u) :
    ∀ᶠ n in atTop, Y.act (M.a n) P = P := by
  obtain ⟨w, hw⟩ := exists_place_above K ℓ
  have hr := h w (IsDedekindDomain.HeightOneSpectrum.ext hw.over.symm)
  obtain ⟨σ, hσ⟩ := complex_restrict_surjective (KAb K) (recK K u)
  have he := Y.change_eq_of_single_block (P := P) hu.2.1 hu.1.1 hu.2.2 h hσ
  exact (Y.eventually_act M σ hσ (Y.defined_of_returns hr) (Y.finiteOrbit_of_returns hr)).mono
    fun _ hn => hn.trans he

private lemma ReturnsAbove.eventually_act_block_change [IsProper Y.π]
    (h : Y.ReturnsAbove (Y.change i Z) ℓ) (hu : u ∈ blockKernel S ℓ) (M : MovingIdeals u) :
    ∀ᶠ n in atTop, Y.act (M.a n) Z = Z :=
  (h.eventually_act_block hu M).mono fun _ hn => Y.change_injective i ((Y.change_act i _ _).trans hn)

namespace WeightedFrame
variable [NumberField D] (C : Y.WeightedFrame Z i)

/-- In a geometric eigenbasis only the diagonal entries require estimates. -/
private theorem firstOrder_of_values (hr : ∀ᶠ n in atTop, Y.act (A n) Z = Z)
    (h : ∀ k, ∀ w : Above D ℓ, Tendsto (fun n => algebraMap D (w.val.adicCompletion D)
      ((IdealCharacter.ofSubmonoid (C.χ k)).value (A n)).val) atTop (𝓝 1)) :
    Y.FirstOrder Z ℓ A := by
  refine ⟨hr, C.J, C.fin, C.dec, C.basis, fun w => ?_⟩
  refine tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Y.tangentMatrix_of_geometric_eigen Z C.basis C.χ C.eigen, Matrix.map_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases he : k = j
  · simp only [he, ite_true]
    exact (tendsto_onReturns_iff_total (C.χ j) _ hr).mpr (h j w)
  · simp only [he, ite_false, map_zero]
    exact tendsto_const_nhds

variable [IsProper Y.π] (hrow : ∀ k, C.row k ∈ S)
include hrow

/-- Any common multiple of the weight denominators works at all return blocks,
including the exceptional blocks of the reference tower. -/
theorem firstOrder_pow {N : ℕ} (hN : ∀ k, C.b k ∣ N)
    (h : Y.ReturnsAbove (Y.change i Z) ℓ) (hu : u ∈ blockKernel S ℓ) (M : MovingIdeals u) :
    Y.FirstOrder Z ℓ (fun n => M.a n ^ N) := by
  have hr := h.eventually_act_block_change hu M
  refine C.firstOrder_of_values (hr.mono fun _ hn => (Y.returnSubmonoid Z).pow_mem hn N) ?_
  intro k w
  let θ := (IdealCharacter.ofSubmonoid (C.χ k)).restrictAway C.m
  have hd := M.eventually_mem_restrictAway (C.χ k) C.m hr
  obtain ⟨r, he⟩ := hN k
  have ht := ((C.law k).tendsto_moving_pow (i.restrictScalars ℚ) C.labels M hd hu.1
    (hrow k) ℓ w).pow r
  rw [one_pow] at ht
  change Tendsto (fun n => algebraMap D (w.val.adicCompletion D) (θ.value (M.a n ^ N)).val)
    atTop (𝓝 1)
  refine ht.congr' (hd.mono fun _ hn => ?_)
  simp only [← map_pow, ← pow_mul, ← he, θ.pow hn, Units.val_pow_eq_pow_val]
  rfl

/-- At a block returning on the entire tower, the reference character converges
without powers. The resulting equality in the coefficient field works at every
place of that field above the block. -/
theorem firstOrder_of_tower (h : ∀ Q ∈ Y.tower (Y.change i Z) C.v, Y.ReturnsAbove Q ℓ)
    (hu : u ∈ blockKernel S ℓ) (M : MovingIdeals u) : Y.FirstOrder Z ℓ M.a := by
  have hr := (h _ (Y.tower_root _ _)).eventually_act_block_change hu M
  have ht : Y.onReturns Z M.a ≤ Y.towerFilter (Y.change i Z) C.v (Y.returnSubmonoid Z) :=
    onReturns_le_towerFilter fun Q hQ => (h Q hQ).eventually_act_block hu M
  refine C.firstOrder_of_values hr fun k w => ?_
  have hd := M.eventually_mem_restrictAway (C.χ k) C.m hr
  have hθ := (tendsto_onReturns_iff_total (C.χ k) C.ι hr).mp ((C.converges k).mono_left ht)
  exact ((C.law k).moving_of_tendsto_padic (i.restrictScalars ℚ) C.labels M hd hu.1
    (hrow k) (C.pos k) C.ι hθ).2 ℓ w

end WeightedFrame

namespace HasRows
variable [IsProper Y.π] (h : Y.HasRows P T) (hTS : T ⊆ S)
include h hTS

/-- One positive exponent for all rational blocks on which the anchor returns. -/
theorem exists_diffId_pow : ∃ N : ℕ, 0 < N ∧ ∀ ℓ, Y.ReturnsAbove P ℓ →
    ∀ u ∈ blockKernel S ℓ, ∀ M : MovingIdeals u, Y.DiffId P ℓ (fun n => M.a n ^ N) := by
  obtain ⟨E, _, _, _, _, i, Z, C, rfl, rfl⟩ := h
  refine ⟨∏ k, C.b k, Finset.prod_pos fun k _ => C.pos k, fun ℓ hr u hu M =>
    ⟨E, inferInstance, inferInstance, inferInstance, i, Z, rfl, ?_⟩⟩
  exact C.firstOrder_pow (fun k => hTS ⟨k, rfl⟩)
    (fun k => Finset.dvd_prod_of_mem C.b (Finset.mem_univ k)) hr hu M

/-- Outside a finite set the moving ideals themselves act to first order as
identity, uniformly in the chosen block-kernel idèle and moving family. -/
theorem eventually_diffId : ∀ᶠ ℓ in cofinite, ∀ u ∈ blockKernel S ℓ,
    ∀ M : MovingIdeals u, Y.DiffId P ℓ M.a := by
  obtain ⟨E, _, _, _, _, i, Z, C, rfl, rfl⟩ := h
  filter_upwards [C.support.eventually_returnsAbove] with ℓ hℓ u hu M
  exact ⟨E, inferInstance, inferInstance, inferInstance, i, Z, rfl,
    C.firstOrder_of_tower (fun k => hTS ⟨k, rfl⟩) hℓ hu M⟩

end HasRows

#print axioms UnramifiedTower.eventually_returnsAbove
#print axioms ReturnsAbove.eventually_act_block
#print axioms WeightedFrame.firstOrder_pow
#print axioms WeightedFrame.firstOrder_of_tower
#print axioms HasRows.exists_diffId_pow
#print axioms HasRows.eventually_diffId
end TorsionFields.Geometry.Model
