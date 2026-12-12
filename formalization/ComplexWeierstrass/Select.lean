import ComplexWeierstrass.Empirical

/-! Compact selection of a finite family of tests, adapted from
Takagi.CompactLaws and Takagi.GoodScales. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Set Filter MeasureTheory
open scoped ENNReal Topology

def stationaryLaws (b : ℝ) : Set (ProbabilityMeasure PhaseTorus) :=
  {μ | MeasurePreserving phaseShift (μ : Measure PhaseTorus) μ ∧ ∀ w : phaseGroup b,
    MeasurePreserving (fun z : PhaseTorus => z+w.val) (μ : Measure PhaseTorus) μ}

private lemma closed_invariant_laws (T : C(PhaseTorus,PhaseTorus)) :
    IsClosed {μ : ProbabilityMeasure PhaseTorus | MeasurePreserving T (μ : Measure PhaseTorus) μ} := by
  have equiv (μ : ProbabilityMeasure PhaseTorus) :
      MeasurePreserving T (μ : Measure PhaseTorus) μ ↔ μ.map T.continuous.measurable.aemeasurable = μ :=
    ⟨fun h => Subtype.ext h.map_eq,fun h => ⟨T.continuous.measurable,congrArg Subtype.val h⟩⟩
  simp_rw [equiv]
  exact isClosed_eq (ProbabilityMeasure.continuous_map T.continuous) continuous_id

theorem compact_stationary_laws (b : ℝ) : IsCompact (stationaryLaws b) := by
  have tr : IsClosed {μ : ProbabilityMeasure PhaseTorus | ∀ w : phaseGroup b,
      MeasurePreserving (fun z : PhaseTorus => z+w.val) (μ : Measure PhaseTorus) μ} := by
    rw [ofPred_forall]
    exact isClosed_iInter (fun w : phaseGroup b =>
      closed_invariant_laws ⟨fun z : PhaseTorus => z+w.val,continuous_id.add continuous_const⟩)
  have closed : IsClosed (stationaryLaws b) := (closed_invariant_laws phaseShift).inter tr
  simpa only [univ_inter] using (isCompact_univ (X:=ProbabilityMeasure PhaseTorus)).inter_right closed

/-- A finite collection of actual open return tests works for every law in
a compact family as soon as each law passes some test. The open union is
in the weak topology, so this selection also applies to nearby empirical laws. -/
theorem finite_good_scale_cover {Ω : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    (laws : Set (ProbabilityMeasure Ω)) (hc : IsCompact laws) (G : ℕ → Set Ω)
    (hG : ∀ m, IsOpen (G m)) (p : ℝ≥0∞)
    (covers : ∀ μ ∈ laws, ∃ m, p < (μ : Measure Ω) (G m)) :
    ∃ ms : Finset ℕ, ∃ U : Set (ProbabilityMeasure Ω), IsOpen U ∧ laws ⊆ U ∧
      ∀ μ ∈ U, ∃ m ∈ ms, p < (μ : Measure Ω) (G m) := by
  let test (m : ℕ) := {μ : ProbabilityMeasure Ω | p < (μ : Measure Ω) (G m)}
  have ho (m : ℕ) : IsOpen (test m) := by
    apply isOpen_iff_mem_nhds.mpr
    intro μ h
    exact eventually_lt_of_lt_liminf (lt_of_lt_of_le h
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (tendsto_id (x := 𝓝 μ)) (hG m)))
  have hsub : laws ⊆ ⋃ m, test m := fun μ h => mem_iUnion.mpr (covers μ h)
  obtain ⟨ms,hm⟩ := hc.elim_finite_subcover test ho hsub
  refine ⟨ms,⋃ m ∈ ms, test m,isOpen_iUnion (fun m => isOpen_iUnion (fun _ => ho m)),hm,?_⟩
  intro μ h
  obtain ⟨m,hm,hμ⟩ := mem_iUnion₂.mp h
  exact ⟨m,hm,hμ⟩

/-- If all weak accumulation points are in the stationary family, the
empirical laws eventually pass one of the finitely selected tests. -/
theorem empirical_finite_good_scales {Ω : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    (laws carrier : Set (ProbabilityMeasure Ω)) (hc : IsCompact laws) (hcarrier : IsCompact carrier)
    (G : ℕ → Set Ω) (hG : ∀ m, IsOpen (G m)) (p : ℝ≥0∞)
    (covers : ∀ μ ∈ laws, ∃ m, p < (μ : Measure Ω) (G m)) :
    ∃ ms : Finset ℕ, ∀ seq : ℕ → ProbabilityMeasure Ω,
      (∀ j, seq j ∈ carrier) → (∀ μ, MapClusterPt μ atTop seq → μ ∈ laws) →
      ∀ᶠ j in atTop, ∃ m ∈ ms, p < (seq j : Measure Ω) (G m) := by
  obtain ⟨ms,U,ho,hs,pass⟩ := finite_good_scale_cover laws hc G hG p covers
  refine ⟨ms,?_⟩
  intro seq hcarr cluster
  suffices ev : ∀ᶠ j in atTop, seq j ∈ U from ev.mono (fun j hj => pass (seq j) hj)
  by_contra fail
  have freq : ∃ᶠ j in atTop, seq j ∈ carrier ∩ Uᶜ := by
    exact (not_eventually.mp fail).mono (fun j hj => ⟨hcarr j,hj⟩)
  obtain ⟨μ,hμ,hlim⟩ := (hcarrier.inter_right ho.isClosed_compl).exists_mapClusterPt_of_frequently freq
  exact hμ.2 (hs (cluster μ hlim))

end ComplexWeierstrass.Transfer
