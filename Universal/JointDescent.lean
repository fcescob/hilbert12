import Universal.PhaseConductor
import Universal.RayCyclo
import Universal.FrobeniusLabel
import Universal.Compute

/-! Simultaneous descent. The prescribed field, the cyclotomic motion and the
phase characters require different reasons for factoring through the same modulus. -/
noncomputable section
namespace TorsionFields.Ground
open NumberField IsDedekindDomain Hilbert12
open scoped Classical TorsionFields.Ray

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {x : K}
  {A : Budget.Data x} {k M : ℕ} [NeZero M] {a : Fin k → Block k} {e : Fin k → 𝓞 K}
  {L : IntermediateField K ℂ} [Normal K L] {m b : Modulus K}

omit [Algebra K ℂ] [NeZero M] in
lemma divides_full (hreal : b.realPlaces = Finset.univ) (hb : b.finite = full m.finite A M e) :
    m.Divides b := ⟨hb.le.trans Ideal.mul_le_left,by rw [hreal]; exact Finset.subset_univ _⟩

theorem tuple_factors (hx : ‖algebraMap K ℂ x‖ < 1) (h : L ≤ ray m)
    (he : ∀ i, Exclusion A (a i) (e i)) (hd : ∀ i, (a i).m ∣ M)
    (hreal : b.realPlaces = Finset.univ) (hb : b.finite = full m.finite A M e) :
    ∃ π : RayClass b →* Product L M a, ∀ σ, π (Ray.classOf b σ) = tuple x hx L M a σ := by
  have hk : (Ray.classOf b).ker ≤ (tuple x hx L M a).ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    have hr := Ray.label_classOf h σ
    rw [← Ray.classOf_map (divides_full hreal hb) σ,hσ,map_one,map_one] at hr
    have hl : b.finite ≤ Ideal.span {(M : 𝓞 K)} := by
      rw [hb,full,sieve]
      exact Ideal.mul_le_right.trans (Ideal.mul_le_left.trans (Ideal.pow_le_self (by decide)))
    have hc := cyc_eq_one_of_classOf_eq_one hreal hl hσ
    let s : Modulus K := ⟨sieve A M e,sieve_ne_bot _ (fun i => (he i).1),Finset.univ⟩
    have hs : s.Divides b := ⟨hb.le.trans Ideal.mul_le_right,by rw [hreal]⟩
    have ht : Ray.classOf s σ = 1 := by rw [← Ray.classOf_map hs,hσ,map_one]
    have hp := phase_eq_one_of_classOf_eq_one hx he hd rfl rfl ht
    exact Prod.ext hr.symm (Prod.ext hc (funext fun i => rootsOfUnity.coe_injective (hp i)))
  exact ⟨MonoidHom.liftOfSurjective (Ray.classOf b) (Ray.classOf_surjective b)
    ⟨tuple x hx L M a,hk⟩,fun _ => MonoidHom.liftOfRightInverse_comp_apply ..⟩

/-- The selected residue tests, with no upper field, lift or arbitrary complex
root choice among the data. -/
def RowAt {G : Type} [Group G] (A : Budget.Data x) (q : RayClass m →* G) (hm : m.Divides b)
    (P : PrimeTo b) (r : Entry G M a) : Prop :=
  ∃ hp : P.val.IsPrime, Row A ⟨P.val,hp,P.2.1⟩ (q (idealClass m (primeToMap hm P))) r

theorem rowAt_iff (hx : ‖algebraMap K ℂ x‖ < 1) (h : L ≤ ray m)
    (he : ∀ i, Exclusion A (a i) (e i)) (hd : ∀ i, (a i).m ∣ M)
    (hb : b.finite = full m.finite A M e) (hm : m.Divides b)
    {π : RayClass b →* Product L M a} (hπ : ∀ σ, π (Ray.classOf b σ) = tuple x hx L M a σ)
    (P : PrimeTo b) (hp : P.val.IsPrime) (r : Product L M a) :
    RowAt A (Ray.label h) hm P r ↔ r = π (idealClass b P) := by
  let v : HeightOneSpectrum (𝓞 K) := ⟨P.val,hp,P.2.1⟩
  have hv : bad A M e ∉ v.asIdeal := by
    apply ((not_le_full (I := m.finite)).mp ?_).2
    rw [← hb]
    exact fun h' => hp.ne_top ((sup_eq_left.mpr h').symm.trans P.2.2)
  obtain ⟨E,hfin,hgal,hle,hM,hE⟩ := exists_extension x hx (ray b) M a
  have : NumberField E := NumberField.of_module_finite K E
  obtain ⟨w,hw⟩ := above E v
  obtain ⟨σ,⟨s⟩⟩ := LocalFrobenius.exists_lift v w
  have hc := classOf_lift b P hp hle s
  have hg : Ray.label h (idealClass m (primeToMap hm P)) = σ.restrictNormal L := by
    rw [← rayClassMap_idealClass,← hc,Ray.classOf_map,Ray.label_classOf]
  rw [← hc,hπ,← row_iff hx he hd hv hM hE s]
  exact ⟨by rintro ⟨_,hr⟩; rw [← hg]; exact hr,fun hr => ⟨hp,by rw [hg]; exact hr⟩⟩

/-- No spurious tuples: generating the signed ground group gives exactly the
simultaneous action image, even if the ray level is larger than necessary. -/
theorem generated_rows (hx : ‖algebraMap K ℂ x‖ < 1) (h : L ≤ ray m)
    (he : ∀ i, Exclusion A (a i) (e i)) (hd : ∀ i, (a i).m ∣ M)
    (hreal : b.realPlaces = Finset.univ) (hb : b.finite = full m.finite A M e)
    (hm : m.Divides b) (S : Finset (PrimeTo b)) (hp : ∀ P ∈ S, P.val.IsPrime)
    (hS : Subgroup.closure (idealClass b '' (S : Set _)) = ⊤) :
    (∀ P ∈ S, ∃! r : Product L M a, RowAt A (Ray.label h) hm P r) ∧
    Subgroup.closure {r | ∃ P ∈ S, RowAt A (Ray.label h) hm P r} = (tuple x hx L M a).range := by
  obtain ⟨π,hπ⟩ := tuple_factors hx h he hd hreal hb
  have test := fun P hP => rowAt_iff hx h he hd hb hm hπ P (hp P hP)
  constructor
  · intro P hP
    exact ⟨_,(test P hP _).mpr rfl,fun _ hr => (test P hP _).mp hr⟩
  have hset : {r | ∃ P ∈ S, RowAt A (Ray.label h) hm P r} = π '' (idealClass b '' (S : Set _)) := by
    ext r
    constructor
    · rintro ⟨P,hP,hr⟩
      exact ⟨_,⟨P,hP,rfl⟩,((test P hP r).mp hr).symm⟩
    · rintro ⟨_,⟨P,hP,rfl⟩,rfl⟩
      exact ⟨P,hP,(test P hP _).mpr rfl⟩
  rw [hset,← MonoidHom.map_closure,hS]
  ext r
  constructor
  · rintro ⟨g,_,rfl⟩
    obtain ⟨σ,rfl⟩ := Ray.classOf_surjective b g
    exact ⟨σ,(hπ σ).symm⟩
  · rintro ⟨σ,rfl⟩
    exact ⟨_,Subgroup.mem_top _,hπ σ⟩

end TorsionFields.Ground
