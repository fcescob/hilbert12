import Research.Geometry.GridWeightsLocal

/-! Simultaneous inverse levels over `ℂ` are independent of the observing
place. Their cardinalities recover the upper-set counts for all conjugates
of the weight rows, with multiplicities. -/
noncomputable section
namespace TorsionFields.Geometry.Model
open AlgebraicGeometry Hilbert12 Hilbert12.NyllBridge NumberField Filter SplitValuations
open TorsionFields.Rigidity.CM
open scoped Classical Pointwise

variable {K D : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field D] [NumberField D]
  [Algebra K D] [IsGalois ℚ D] {Y : Model K} {Z : Y.Pt D}
  {J : Type} [Fintype J] [DecidableEq J]

namespace GridWeights.Family
variable {i : D →ₐ[K] ℂ} {j : Emb K → K →ₐ[ℚ] D}
  {χ : J → Y.returnSubmonoid Z →* Dˣ} {m : Modulus K} (F : Family i j χ m)

/-- The same complex intersection is used for every admissible lift of `S`. -/
def count (S : Set (Emb K)) : ℕ :=
  Nat.log F.p.val (Nat.card {Q : Y.Pt ℂ // ∀ τ ∈ S,
    Y.act (primeId (contract (j τ) F.W)) Q = Y.change i Z})

variable {b : J → ℕ} (hb : ∀ k, 0 < b k)
  (hw : ∀ k, ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m).WeightLaw j (b k)
    ((b k : ℤ) • indicator (F.row k)))
include hb hw

/-- The return stays fixed, while the observing prime moves by `g⁻¹`.
This tests membership of the original label in the translate by `g`. -/
theorem dvd_value_iff (g : Aut) (τ : Emb K) (k : J) :
    (F.p.val : ℤ_[F.p]) ∣ (F.above g).diag.value (F.prime τ) k ↔ τ ∈ g • F.row k := by
  have he := (hw k).ord_smul (hb k) (i.restrictScalars ℚ) F.hj F.hs F.hW τ (F.mem_domain k τ) g⁻¹
  rw [F.value_eq] at he
  rw [SplitPlaceTransport.dvd_iff F.hs _ ((F.above g).value _ k), he,
    Set.mem_smul_set_iff_inv_smul_mem, indicator]
  by_cases h : g⁻¹ • τ ∈ F.row k <;> simp [h]

variable [IsProper Y.π] (ho : (Set.range fun a => Y.act a Z).Finite)
include ho

/-- Membership of the distinguished label makes the chart's first-level
condition redundant. Every remaining condition kills an axis exactly when
its label belongs to that axis's translated row. -/
theorem card_inter (g : Aut) (S : Set (Emb K))
    (hg : g • IsScalarTower.toAlgHom ℚ K ℂ ∈ S) :
    Nat.card {Q : Y.Pt ℂ // ∀ τ ∈ S, Y.act (primeId (contract (j τ) F.W)) Q = Y.change i Z} =
      F.p.val ^ (Finset.univ.filter fun k => S ⊆ g • F.row k).card := by
  have hc := (F.above g).diag.card_firstFiber_inter_over ho i (F.prime '' S)
  refine Eq.trans ?_ (hc.trans ?_)
  · apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro Q
    constructor
    · intro h
      refine ⟨h _ hg, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      exact h τ hτ
    · exact fun h τ hτ => h.2 _ (Set.mem_image_of_mem F.prime hτ)
  · apply congrArg (fun n : ℕ => F.p.val ^ n)
    apply congrArg Finset.card
    refine Finset.filter_congr fun k _ => ?_
    rw [Set.forall_mem_image]
    exact ⟨fun h τ hτ => (F.dvd_value_iff hb hw g τ k).mp (h hτ),
      fun h τ hτ => (F.dvd_value_iff hb hw g τ k).mpr (h hτ)⟩

theorem gridCounts : GridCounts Aut (IsScalarTower.toAlgHom ℚ K ℂ) F.row F.count := by
  refine ⟨F.base_mem, fun g S hg => ?_⟩
  rw [count, F.card_inter hb hw ho g S hg, Nat.log_pow F.p.property.one_lt]

#print axioms card_inter
#print axioms gridCounts
end GridWeights.Family

/-- One sufficiently large completely split rational prime outside the
modulus turns the given powered weight laws into allowed indicator laws.
The original denominators are retained, even for repeated characters. -/
theorem exists_allowed_of_splitCharts [IsProper Y.π] (i : D →ₐ[K] ℂ)
    (j : Emb K → K →ₐ[ℚ] D) (hj : ∀ τ, (i.restrictScalars ℚ).comp (j τ) = τ)
    (χ : J → Y.returnSubmonoid Z →* Dˣ) (m : Modulus K)
    (ho : (Set.range fun a => Y.act a Z).Finite)
    (hc : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (ι : D →+* ℚ_[p]),
      ∃ (C : Y.SplitChart Z ι (SplitPlaceTransport.center (ι.comp (algebraMap K D))) J)
        (A : C.Diagonal), ∀ a k, (A.value a k : ℚ_[p]) = ι (χ k a).val)
    (b : J → ℕ) (n : J → Emb K → ℤ) (hb : ∀ k, 0 < b k)
    (hw : ∀ k, ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m).WeightLaw j (b k) (n k)) :
    ∃ A : J → Row K, ∀ k, Allowed (Fintype.card J) (A k) ∧
      ((IdealCharacter.ofSubmonoid (χ k)).restrictAway m).WeightLaw j (b k)
        ((b k : ℤ) • indicator (A k)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  obtain ⟨p, hp, hs, ⟨W, hW⟩, hm, -⟩ :=
    exists_split (Finset.range N) (finiteExponents m).support (∅ : Finset (Place D))
  have hframe (ι : D →+* ℚ_[p]) : Nonempty
      (GridWeights.Frame χ ι (SplitPlaceTransport.center (ι.comp (algebraMap K D)))) := by
    obtain ⟨C, A, ha⟩ := hN p.val (Nat.le_of_not_gt (Finset.mem_range.not.mp hp)) ι
    exact ⟨⟨C, A, ha⟩⟩
  obtain ⟨F⟩ := GridWeights.nonempty_family hj hs hW hm hframe
  have law (k : J) := F.indicator_law k (hw k)
  have hg := F.gridCounts hb law ho
  exact ⟨F.row, fun k => ⟨(law k).allowed k (hb k) (i.restrictScalars ℚ) hj hg, law k⟩⟩

#print axioms exists_allowed_of_splitCharts
end TorsionFields.Geometry.Model
