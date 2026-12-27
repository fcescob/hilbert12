import Research.InverseSpectrum
import Research.VerticalRank
import Mathlib.RingTheory.Ideal.Height

namespace TorsionFields.Rigidity.InverseSpectrum

open Function PrimeSpectrum Module IsLocalRing

section Degree

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- The extension of residue fields is the extension of fraction fields of the
induced map on the two integral quotients. -/
private theorem degree_quotient_rank {g : A →+* B} {p : PrimeSpectrum A} {q : PrimeSpectrum B}
    (h : p.asIdeal = q.asIdeal.comap g) :
    residueDegree g q = @finrank (A ⧸ p.asIdeal) (B ⧸ q.asIdeal) _ _
      (Ideal.quotientMap q.asIdeal g h.le).toModule := by
  let := g.toAlgebra
  have : q.asIdeal.LiesOver p.asIdeal := ⟨h⟩
  let := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  let := (Ideal.quotientMap q.asIdeal g h.le).toAlgebra
  change q.asIdeal.inertiaDeg A = finrank (A ⧸ p.asIdeal) (B ⧸ q.asIdeal)
  rw [Ideal.inertiaDeg_eq p.asIdeal q.asIdeal]
  let := ((algebraMap (B ⧸ q.asIdeal) q.asIdeal.ResidueField).comp
    (algebraMap (A ⧸ p.asIdeal) (B ⧸ q.asIdeal))).toAlgebra
  have : IsScalarTower (A ⧸ p.asIdeal) (B ⧸ q.asIdeal) q.asIdeal.ResidueField :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower (A ⧸ p.asIdeal) p.asIdeal.ResidueField q.asIdeal.ResidueField := by
    refine .of_algebraMap_eq fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change algebraMap B q.asIdeal.ResidueField (algebraMap A B x) =
      algebraMap p.asIdeal.ResidueField q.asIdeal.ResidueField (algebraMap A p.asIdeal.ResidueField x)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact IsFractionRing.finrank_eq _ _ _ _

private theorem degree_surjective {g : A →+* B} (hg : Surjective g) (q : PrimeSpectrum B) :
    residueDegree g q = 1 := by
  rw [degree_quotient_rank (g := g) (p := comap g q) (q := q) rfl]
  let := (Ideal.quotientMap q.asIdeal g le_rfl).toAlgebra
  exact finrank_of_bijective_algebraMap (R := A ⧸ q.asIdeal.comap g) (S := B ⧸ q.asIdeal)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective hg⟩

private theorem degree_comp (g : A →+* B) (h : B →+* C) (q : PrimeSpectrum C) :
    residueDegree (h.comp g) q = residueDegree g (comap h q) * residueDegree h q := by
  let := g.toAlgebra
  let := h.toAlgebra
  let := (h.comp g).toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : q.asIdeal.LiesOver (comap h q).asIdeal := ⟨rfl⟩
  exact Ideal.inertiaDeg_tower (comap h q).asIdeal q.asIdeal

/-- Over a singleton fiber, the source stalk localizes the whole finite module.
Thus its rank is unchanged, and the degree at the closed point is the original
inertia degree. -/
private theorem singleton_stalk [IsDomain A] {g : A →+* B} (hg : g.Finite)
    (hinj : Injective g) {p : PrimeSpectrum A} {q : PrimeSpectrum B}
    (hq : ∀ y, comap g y = p ↔ y = q) :
    let σ := Localization.localRingHom p.asIdeal q.asIdeal g
      (congrArg PrimeSpectrum.asIdeal ((hq q).mpr rfl).symm)
    letI : IsLocalHom σ := Localization.isLocalHom_localRingHom _ _ _ _
    σ.Finite ∧ Injective σ ∧
      @finrank _ _ _ _ σ.toModule = @finrank A B _ _ g.toModule ∧
      @finrank _ _ _ _ (ResidueField.map σ).toModule = residueDegree g q := by
  let := g.toAlgebra
  have : Module.Finite A B := hg
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have hover : q.asIdeal.LiesOver p.asIdeal :=
    ⟨congrArg PrimeSpectrum.asIdeal ((hq q).mpr rfl).symm⟩
  have hsingle : p.asIdeal.primesOver B = {q.asIdeal} := by
    ext J
    constructor
    · rintro ⟨hJ, hJp⟩
      exact congrArg PrimeSpectrum.asIdeal ((hq ⟨J, hJ⟩).mp (PrimeSpectrum.ext hJp.1.symm))
    · rintro rfl
      exact ⟨q.isPrime, hover⟩
  let Ap := Localization.AtPrime p.asIdeal
  let Bq := Localization.AtPrime q.asIdeal
  let := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  have : IsLocalization (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl) Bq := by
    refine (IsLocalization.iff_of_le_of_exists_dvd _ q.asIdeal.primeCompl ?_ ?_).mpr
      (inferInstanceAs (IsLocalization q.asIdeal.primeCompl Bq))
    · rintro _ ⟨a, ha, rfl⟩
      exact fun ha' ↦ ha (hover.1.symm ▸ (show a ∈ q.asIdeal.under A from ha'))
    · intro b hb
      obtain ⟨a, ha, hba⟩ :=
        Ideal.exists_notMem_dvd_algebraMap_of_primesOver_eq_singleton hsingle b hb
      exact ⟨algebraMap A B a, ⟨a, ha, rfl⟩, hba⟩
  let l := (IsScalarTower.toAlgHom A B Bq).toLinearMap
  have : IsLocalizedModule p.asIdeal.primeCompl l := isLocalizedModule_iff_isLocalization.mpr
    (by assumption)
  refine ⟨Localization.finite_of_primesOver_eq_singleton hsingle,
    Localization.localRingHom_injective_of_primesOver_eq_singleton hsingle, ?_, ?_⟩
  · change finrank Ap Bq = finrank A B
    have hreg := p.asIdeal.primeCompl_le_nonZeroDivisors
    exact (IsLocalization.finrank_eq Ap _ hreg).trans (IsLocalizedModule.finrank_eq _ l hreg)
  · change @finrank _ _ _ _ (ResidueField.map (algebraMap Ap Bq)).toModule =
      q.asIdeal.inertiaDeg A
    rw [Ideal.inertiaDeg_eq p.asIdeal q.asIdeal]
    congr 1
    apply Module.ext'
    intro x y
    obtain ⟨x, rfl⟩ := residue_surjective x
    rfl

end Degree

variable {D : Type*} [CommRing D] [IsDomain D] [IsNoetherianRing D]

private theorem local_rank [IsLocalRing D] [Ring.KrullDimLE 1 D]
    {σ : D →+* D} [IsLocalHom σ] (hfin : σ.Finite) (hinj : Injective σ)
    {x : D} (hx : x ≠ 0) (hnu : ¬ IsUnit x) {e : ℕ} (hpow : σ x = x ^ e) :
    @finrank D D _ _ σ.toModule =
      e * @finrank _ _ _ _ (ResidueField.map σ).toModule := by
  have h := VerticalRank.finrank_mul_length σ hfin hinj hx
  rw [hpow] at h
  change _ * Ring.ord D x = _ * Ring.ord D (x ^ e) at h
  have hreg := mem_nonZeroDivisors_iff_ne_zero.mpr hx
  rw [Ring.ord_pow hreg, nsmul_eq_mul, ← mul_assoc, mul_comm _ (e : ℕ∞), ← Nat.cast_mul] at h
  have hpos : Ring.ord D x ≠ 0 := by
    rwa [Ring.ord, Ne, length_eq_zero_iff, Submodule.Quotient.subsingleton_iff,
      Ideal.span_singleton_eq_top]
  exact Nat.cast_injective (R := ℕ∞)
    ((ENat.mul_left_strictMono hpos (Ring.ord_ne_top hreg)).injective h)

/-- Localize a domain at the unique prime over a height-one point. -/
private theorem domain_rank {g : D →+* D} (hg : g.Finite) (hinj : Injective g)
    {t : PrimeSpectrum D} (ht : TotallyFixed g t) (hd : t.asIdeal.height ≤ ↑(1 : ℕ))
    {x : D} (hx : x ≠ 0) (hxt : x ∈ t.asIdeal) {e : ℕ} (hpow : g x = x ^ e) :
    @finrank D D _ _ g.toModule = e * residueDegree g t := by
  let L := Localization.AtPrime t.asIdeal
  have : Ring.KrullDimLE 1 L := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height t.asIdeal]
    exact WithBot.coe_le_coe.mpr hd
  have hover : t.asIdeal = t.asIdeal.comap g := congrArg PrimeSpectrum.asIdeal ht.fixed.symm
  let σ := Localization.localRingHom t.asIdeal t.asIdeal g hover
  have : IsLocalHom σ := Localization.isLocalHom_localRingHom _ _ _ _
  obtain ⟨hfin, hi, hrank, hdeg⟩ := singleton_stalk hg hinj (p := t) (q := t) ht
  have hx' : algebraMap D L x ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsLocalization.injective L
      t.asIdeal.primeCompl_le_nonZeroDivisors) (mem_nonZeroDivisors_iff_ne_zero.mpr hx)
  have hnu : ¬ IsUnit (algebraMap D L x) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L t.asIdeal x).mpr hxt
  have hpow' : σ (algebraMap D L x) = algebraMap D L x ^ e :=
    (Localization.localRingHom_to_map _ _ g hover x).trans
      ((congrArg (algebraMap D L) hpow).trans (map_pow _ _ _))
  rw [← hrank, ← hdeg]
  exact local_rank hfin hi hx' hnu hpow'

variable {R : Type*} [CommRing R]

private theorem quotient_height {P T : PrimeSpectrum R} (hPT : P ⋖ T)
    {t : PrimeSpectrum (R ⧸ P.asIdeal)} (ht : comap (Ideal.Quotient.mk P.asIdeal) t = T) :
    t.asIdeal.height ≤ ↑(1 : ℕ) := by
  refine Ideal.height_le_iff.mpr fun J hJ hlt ↦ ?_
  have hb : J = ⊥ := by
    by_contra hne
    let mk := Ideal.Quotient.mk P.asIdeal
    have hs := RingHom.strictMono_comap_of_surjective (f := mk) Ideal.Quotient.mk_surjective
    let b : PrimeSpectrum (R ⧸ P.asIdeal) := ⟨⊥, inferInstance⟩
    let j : PrimeSpectrum (R ⧸ P.asIdeal) := ⟨J, hJ⟩
    have hb : comap mk b = P := PrimeSpectrum.ext Ideal.mk_ker
    have h₁ := hs ((asIdeal_lt_asIdeal b j).mp (bot_lt_iff_ne_bot.mpr hne))
    have h₂ := hs ((asIdeal_lt_asIdeal j t).mp hlt)
    exact hPT.2 (hb.symm.trans_lt h₁) (h₂.trans_eq ht)
  rw [Ideal.height_eq_zero_iff_eq_bot.mpr hb, Nat.cast_one]
  exact zero_lt_one

variable [IsNoetherianRing R]

/-- Along adjacent fixed primes the generic residue degree is the vanishing
exponent times the special residue degree. -/
theorem adjacentDegree {f : R →+* R} (hf : f.Finite) (hinj : Injective f)
    {P T : PrimeSpectrum R} (hP : TotallyFixed f P) (hT : TotallyFixed f T) (hPT : P ⋖ T)
    {ν : R} (hin : ν ∈ T.asIdeal) (hout : ν ∉ P.asIdeal) {e : ℕ} (he : 0 < e)
    (hpow : f ν - ν ^ e ∈ P.asIdeal) : residueDegree f P = e * residueDegree f T := by
  -- The quotient map is injective by fixedness alone, and length counts even exponent zero.
  have _ := hinj
  have _ := he
  let mk := Ideal.Quotient.mk P.asIdeal
  have hmk : Surjective mk := Ideal.Quotient.mk_surjective
  have hle : P.asIdeal ≤ T.asIdeal := hPT.1.le
  let t : PrimeSpectrum (R ⧸ P.asIdeal) :=
    ⟨T.asIdeal.map mk, Ideal.isPrime_map_quotientMk_of_isPrime hle⟩
  have ht : comap mk t = T := by
    apply PrimeSpectrum.ext
    change (T.asIdeal.map mk).comap mk = T.asIdeal
    rw [Ideal.comap_map_of_surjective mk hmk, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr hle]
  have hp : P.asIdeal = P.asIdeal.comap f := congrArg PrimeSpectrum.asIdeal hP.fixed.symm
  let g := Ideal.quotientMap P.asIdeal f hp.le
  have hcomm : g.comp mk = mk.comp f := Ideal.quotientMap_comp_mk hp.le
  have hg : g.Finite := by
    apply RingHom.Finite.of_comp_finite (f := mk)
    rw [hcomm]
    exact (RingHom.Finite.of_surjective mk hmk).comp hf
  have hi : Injective g := Ideal.quotientMap_injective' hp.ge
  have hfix : TotallyFixed g t := by
    intro y
    rw [← (comap_injective_of_surjective mk hmk).eq_iff, ht]
    have hc : comap mk (comap g y) = comap f (comap mk y) :=
      congrFun (congrArg PrimeSpectrum.comap hcomm) y
    rw [hc, hT, ← ht, (comap_injective_of_surjective mk hmk).eq_iff]
  have hdeg := congrArg (fun σ ↦ residueDegree σ t) hcomm
  rw [degree_comp, degree_comp, degree_surjective hmk, degree_surjective hmk, ht,
    one_mul, mul_one] at hdeg
  have hne : mk ν ≠ 0 := fun h ↦ hout (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hpow' : g (mk ν) = mk ν ^ e := by
    rw [← map_pow]
    exact Ideal.Quotient.eq.mpr hpow
  rw [degree_quotient_rank hp, ← hdeg]
  exact domain_rank hg hi hfix (quotient_height hPT ht) hne (Ideal.mem_map_of_mem mk hin) hpow'

end TorsionFields.Rigidity.InverseSpectrum
