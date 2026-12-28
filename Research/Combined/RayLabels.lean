import Research.Combined.Marks

noncomputable section
namespace TorsionFields.Combined
open NumberField Hilbert12 Atlas.PointAssembly ArithmeticFormula
open AnalyticExpression FixedBasisArithmetic RayCanonicalization

variable {K : Type} [Field K] [NumberField K]

theorem reads_unique {n : ℕ} {m l : Modulus K} {I J : Ideal (𝓞 K)}
    (h : Reads n m I) (h' : Reads n l J) : m = l ∧ SameRay m I J := by
  have hm : m = l := by
    have hf : m.finite = l.finite :=
      FractionalIdeal.coeIdeal_injective (K := K) (h.1.symm.trans h'.1)
    have hr : m.realPlaces = l.realPlaces :=
      Finset.ext fun v => (h.2.1 v).symm.trans (h'.2.1 v)
    cases m
    cases l
    cases hf
    cases hr
    rfl
  subst l
  obtain ⟨x, hx, a, ha, hax⟩ := h.2.2
  obtain ⟨y, hy, b, hb, hby⟩ := h'.2.2
  have hxy : x = y := Subtype.ext (Units.ext (hx.trans hy.symm))
  subst y
  exact ⟨rfl, a, b, ha, hb, hax.symm.trans hby⟩

variable [Algebra K ℂ]

private theorem canonical_reads (C : ClassFieldTheory K) {check : ℕ → Bool}
    (hCheck : ExposedRayCheckerSpec (record K) check) (m : Modulus K)
    (p : exposedRayProgram.Admissible m) {n : ℕ} (hn : record K n = p.val.1) :
    ∃ a : PrimeTo m, Reads (canonicalCode (fun _ => true) check n) m a.val ∧
      idealClass m a = exposedRayPointClassEquiv C m (Quotient.mk _ p) := by
  let b := canonicalCode (fun _ => true) check n
  have hCandidate : ∃ q : exposedRayProgram.Admissible m,
      record K b = q.val.1 ∧ exposedRayProgram.Relation m p q := by
    rcases canonicalCode_candidate (fun _ => true) check n with he | ⟨_, hw⟩
    · exact ⟨p, (congrArg (record K) he).trans hn, (exposedRayPointModel C m).equivalence.refl p⟩
    · exact (hCheck m p n hn b).mp hw
  obtain ⟨q, hq, hpq⟩ := hCandidate
  have he : (Quotient.mk _ p : (exposedRayPointModel C m).Points) = Quotient.mk _ q :=
    Quotient.sound hpq
  obtain ⟨hI, ⟨hf, hr⟩, x, hx⟩ := (exposedRayAdmissibility_iff m q.val).mp q.property
  obtain ⟨a, ha⟩ := idealClass_surjective_exact m (exposedRayPointClassEquiv C m (Quotient.mk _ q))
  rw [he]
  refine ⟨a, ?_, ha⟩
  unfold Reads
  rw [hq]
  exact ⟨hf, hr, x, hx.trans hI.symm, a, rfl,
    (exposedRayPointClassEquiv_mk C m q x hx).symm.trans ha.symm⟩

/-- A common closed coordinate whose labels themselves decode to the marked ray classes. -/
theorem exists_rayLabels (C : ClassFieldTheory K) :
    ∃ (coordinate : AnalyticExpression 5 0)
      (label : (Σ m : Modulus K, (exposedRayPointModel C m).Points) → ℕ),
      Function.Injective label ∧
      (∀ (m : Modulus K) (p : exposedRayProgram.Admissible m),
        coordinate.EvaluatesAt (fun i => algebraMap K ℂ (p.val.1 i))
          (label ⟨m, Quotient.mk _ p⟩ : ℂ)) ∧
      ∀ (m : Modulus K) (p : (exposedRayPointModel C m).Points),
        ∃ a : PrimeTo m, Reads (label ⟨m, p⟩) m a.val ∧
          idealClass m a = exposedRayPointClassEquiv C m p := by
  obtain ⟨check, hCheck, hPartrec⟩ := exists_recordRayChecker (fieldBasis K) (intBasis K) (bases_match K)
  have hSurj : Function.Surjective (record K) := recordValue_surjective (fieldBasis K)
  obtain ⟨payload, label, hPayload, hInjective, hLabel⟩ :=
    exists_exposedRayCanonicalLabels C (record K) hSurj check hCheck hPartrec
  have hCode (m : Modulus K) (p : exposedRayProgram.Admissible m) (n : ℕ)
      (hn : record K n = p.val.1) :
      canonicalCode (fun _ => true) check n = label ⟨m, Quotient.mk _ p⟩ :=
    Nat.cast_injective (R := ℂ) ((hPayload 0 n).functional (hLabel m p n hn 0))
  obtain ⟨row, hRow⟩ := exists_recordValue_expressions (r := 5) (fieldBasis K) 5
  obtain ⟨coordinate, hCoordinate⟩ := exists_algebraicRowAverage row payload
  refine ⟨coordinate, label, hInjective, ?_, ?_⟩
  · intro m p
    let input (i : Fin 5) := algebraMap K ℂ (p.val.1 i)
    let rows (n : ℕ) (i : Fin 5) := algebraMap K ℂ (record K n i)
    have hIndices (n : ℕ) : Fin.cons n Fin.elim0 = ![n] := by
      funext i
      fin_cases i
      rfl
    apply hCoordinate input rows (fun n => (canonicalCode (fun _ => true) check n : ℂ))
      (label ⟨m, Quotient.mk _ p⟩ : ℂ) (fun i => Scalar.alg (p.val.1 i))
      (fun n i => Scalar.alg (record K n i))
    · intro n i
      rw [hIndices]
      exact hRow input n i
    · intro n
      rw [hIndices]
      exact hPayload input n
    · obtain ⟨n, hn⟩ := hSurj p.val.1
      exact ⟨n, congrArg (fun xs (i : Fin 5) => algebraMap K ℂ (xs i)) hn⟩
    · intro n hn
      exact congrArg Nat.cast (hCode m p n (funext fun i =>
        (algebraMap K ℂ).injective (congrFun hn i)))
  · intro m p
    induction p using Quotient.inductionOn with
    | _ q =>
      obtain ⟨n, hn⟩ := hSurj q.val.1
      rw [← hCode m q n hn]
      exact canonical_reads C hCheck m q hn

end TorsionFields.Combined
