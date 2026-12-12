import ComplexWeierstrass.SliceGeometry

/-! Compact sections of a Hölder space graph and the implication A → B. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Set Metric Filter Slicing
open scoped ENNReal NNReal Topology

private theorem full_mass {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {S : Set X} (h : ∀ᵐ z ∂ν, z ∈ S) : ν S ≠ 0 := by
  intro eq
  obtain ⟨z,hz,hz'⟩ := (h.and (measure_eq_zero_iff_ae_notMem.mp eq)).exists
  exact hz' hz

private theorem exact_sets {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : Set X} {d : ℝ} (hd : 0 ≤ d) (U : PowerCover T d) (H : ENNReal.ofReal d ≤ dimH T) :
    dimH T = ENNReal.ofReal d ∧ BoxDimension T d :=
  ⟨le_antisymm (U.upperBox.dimH_le hd) H, lowerBox_of_dimH H, U.upperBox⟩

/-- Only the lower local dimension of the graph measure is needed. The
time, image and graph dimensions are all attained on one compact set. -/
theorem compact_section {α C : ℝ} (ha : 0 < α) (ha1 : α < 1) (hC : 0 < C)
    {f : ℝ → ℂ} (hf : Continuous f)
    (holder : ∀ x y, |x-y| ≤ 1 → ‖f x-f y‖ ≤ C*|x-y|^α)
    (graph : SmallBalls (observed (track f) times) (3-2*α)) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧
      dimH E = ENNReal.ofReal (1-α) ∧ BoxDimension E (1-α) ∧
      dimH (f '' E) = ENNReal.ofReal (2-2*α) ∧ BoxDimension (f '' E) (2-2*α) ∧
      dimH (spaceGraph f E) = ENNReal.ofReal (2-2*α) ∧ BoxDimension (spaceGraph f E) (2-2*α) := by
  let μ := observed (track f) times
  have hc : Continuous (track f) := continuous_id.prodMk hf
  let : IsProbabilityMeasure μ := observed_probability hc (isBounded_Icc _ _) (by simp [times])
  have hg : ∀ᵐ z ∂μ, z ∈ spaceGraph f times := by
    have H := observed_full hc (show Bornology.IsBounded times from isBounded_Icc _ _)
    rw [show closure times = times from isClosed_Icc.closure_eq] at H
    exact H
  have hd : 0 < 1-α := sub_pos.mpr ha1
  rw [show 3-2*α = 1+2*(1-α) by ring] at graph
  obtain ⟨p,a,ν,hp,hp',reg,hν,hb,hs⟩ :=
    select_slice μ (show 0 < 2*(1-α) by positivity) graph _ hg
  let l := project p ∘ track f
  have hl : Continuous l := (project_cont _).comp hc
  let E := {x | x ∈ times ∧ l x = a}
  have sub : E ⊆ times := fun _ hx => hx.1
  have comp : IsCompact E := (isCompact_Icc.inter_right (isClosed_eq hl continuous_const))
  have sec : Section E f p a := ⟨hp,hp',fun _ hx => hx.2⟩
  have law : μ.map (project p) = (volume.restrict times).map l := by
    unfold μ observed
    rw [Measure.map_map (project_cont p).measurable hc.measurable]
    simp [lengthLaw,times,l]
  rw [law] at reg
  have N : Net E (1-α) := time_net hl (by positivity : 0 < 3*C+2) ha
    (project_holder hC ha1.le hp hp' holder) reg
  have F := sec.fibres hC ha ha1.le holder
  have G := F.cover N
  have hfull : ∀ᵐ z ∂ν, z ∈ spaceGraph f E := by
    filter_upwards [hs] with z hz
    obtain ⟨⟨x,hx,rfl⟩,he⟩ := hz
    exact ⟨x,⟨hx,he⟩,rfl⟩
  have T : ∀ᵐ x ∂ν.map Prod.fst, x ∈ E := by
    apply (ae_map_iff measurable_fst.aemeasurable comp.measurableSet).mpr
    filter_upwards [hfull] with z hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact hx
  let : IsProbabilityMeasure (ν.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have lower := hb.le_dimH (full_mass hfull)
  have lowerT := (F.time_mass hd hfull hb).le_dimH (full_mass T)
  have img : LipschitzWith 1 (Prod.snd : Space → ℂ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one,one_mul,Prod.dist_eq];exact le_max_right _ _
  have P : PowerCover (f '' E) (2*(1-α)) := by
    simpa only [spaceGraph,image_image] using G.image img
  have ET := exact_sets hd.le N.cover lowerT
  have ES := exact_sets (by positivity) G lower
  have EI := exact_sets (by positivity) P (lower.trans sec.height_bound)
  rw [show 2*(1-α) = 2-2*α by ring] at ES EI
  exact ⟨E,comp,sub,ET.1,ET.2,EI.1,EI.2,ES⟩

theorem plus_holder {b α : ℝ} (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, |x-y| ≤ 1 →
      ‖plusCurve b α x-plusCurve b α y‖ ≤ C*|x-y|^α := by
  obtain ⟨C,hC,H⟩ := curve_holder hb ha ha1 le_rfl
  refine ⟨C+4*Real.pi,by positivity,fun x y h => ?_⟩
  have e := firstWave_bound.dist_le_mul x y
  rw [dist_eq_norm,Real.dist_eq] at e
  change _ ≤ 4*Real.pi*|x-y| at e
  simp only [plusCurve,Pi.sub_apply]
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (H 0 x y h)
    (e.trans (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one
      (abs_nonneg _) h ha1.le) (by positivity))))

theorem theoremB_of_rough_graph (H : RoughGraphInput) : TheoremB := by
  intro b a hb ha ha'
  obtain ⟨C,hC,hh⟩ := plus_holder hb ha (by linarith)
  exact compact_section ha (by linarith) hC
    ((continuous_curve hb ha 0).sub firstWave_lipschitz.continuous) hh
    (plus_graph_input H hb ha ha').2.2.smallBalls

theorem theoremB_of_theoremA (H : TheoremA) : TheoremB :=
  theoremB_of_rough_graph (theoremA_iff_rough_graph.mp H)

theorem both_iff_rough_graph : TheoremA ∧ TheoremB ↔ RoughGraphInput :=
  ⟨fun h => theoremA_iff_rough_graph.mp h.1,
    fun h => ⟨theoremA_iff_rough_graph.mpr h,theoremB_of_rough_graph h⟩⟩

end ComplexWeierstrass
