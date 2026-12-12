import ComplexWeierstrass.Rectangles

/-! The exact graph exponent for an ergodic phase law. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter Transfer Takagi
open scoped ENNReal Topology

variable {b l α : ℝ} {P : Measure PhaseTorus} [IsProbabilityMeasure P]

def space (b l : ℝ) (V : PhaseTorus) (x : ℝ) : ℝ × Plane := (x, planar b l V x)

theorem measurable_space (b l : ℝ) (V : PhaseTorus) : Measurable (space b l V) :=
  measurable_id.prodMk (measurable_planar b l V)

theorem graph_rect (b l : ℝ) (V : PhaseTorus) (x r : ℝ) :
    volume.map (space b l V) (closedBall (space b l V x) r) = rectangle b l V x r r := by
  unfold rectangle imageLaw
  rw [Measure.map_apply (measurable_space ..) measurableSet_closedBall,
    Measure.map_apply (measurable_planar ..) measurableSet_closedBall,
    Measure.restrict_apply (measurable_planar _ _ _ measurableSet_closedBall)]
  congr 1
  ext u
  simp only [mem_preimage,mem_inter_iff,mem_closedBall,Prod.dist_eq,space,max_le_iff,
    Real.dist_eq,abs_le,mem_Icc]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h⟩
    exact ⟨h,by constructor <;> linarith⟩
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨by constructor <;> linarith,h⟩

theorem locally_finite (b l : ℝ) (V : PhaseTorus) :
    IsLocallyFiniteMeasure (volume.map (space b l V)) := by
  refine ⟨fun z => ⟨closedBall z 1,closedBall_mem_nhds z zero_lt_one,?_⟩⟩
  rw [Measure.map_apply (measurable_space ..) measurableSet_closedBall]
  refine lt_of_le_of_lt (measure_mono ?_) (isCompact_closedBall z.1 1).measure_lt_top
  intro u hu
  rw [mem_preimage,mem_closedBall,Prod.dist_eq] at hu
  exact mem_closedBall.mpr (max_le_iff.mp hu).1

theorem graph_rate (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    ∀ᵐ V ∂P, Geo (volume.map (space b l V)) b⁻¹
      (Real.log b + exponent P b l * (-Real.log (b⁻¹/l))) := by
  have hp := inv_pos.mpr (zero_lt_one.trans hb)
  have hl₀ := hp.trans hl
  have hq := div_pos hp hl₀
  have hq' := (div_lt_one hl₀).mpr hl
  have eq : l*(b⁻¹/l) = b⁻¹ := by field_simp
  filter_upwards [rectangle_rate hb hl hl' hq hq' erg inv] with V hV
  let _ := locally_finite b l V
  let μ := volume.map (space b l V)
  let f (n : ℕ) (z : ℝ × Plane) :=
    -Real.log (μ.real (closedBall z (b⁻¹^n))) / n
  have mf (n : ℕ) : Measurable (f n) := by
    have H : MeasurableSet {z : (ℝ × Plane) × (ℝ × Plane) | dist z.2 z.1 ≤ b⁻¹^n} :=
      measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
    exact (measurable_measure_prodMk_left (ν:=μ) H).ennreal_toReal.log.neg.div_const _
  apply (ae_map_iff (measurable_space b l V).aemeasurable
    (measurableSet_tendsto _ mf (l:=atTop))).mpr
  filter_upwards [hV] with x hx
  simpa only [f,μ,Measure.real_def,graph_rect,eq] using hx

theorem exact_graph (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    ∀ᵐ V ∂P, ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν ≪ volume →
      Exact (ν.map (space b (b^(-α)) V)) (1+(1-α)*exponent P b (b^(-α))) := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
  have hp := zero_lt_one.trans hb
  have hq := inv_pos.mpr hp
  have hq' := inv_lt_one_of_one_lt₀ hb
  have hb' := Real.log_pos hb
  have eq (t : ℝ) : (Real.log b + t * (-Real.log (b⁻¹/(b^(-α))))) / (-Real.log b⁻¹) =
      1+(1-α)*t := by
    rw [Real.log_div hq.ne' (Real.rpow_pos_of_pos hp _).ne',Real.log_rpow hp,Real.log_inv]
    field_simp
    ring
  filter_upwards [graph_rate hb hl hl' erg inv] with V hV
  let _ := locally_finite b (b^(-α)) V
  intro ν _ hac
  rw [← eq]
  exact (hV.of_ac hq hq' (hac.map (measurable_space ..))).exact hq hq'

end ComplexWeierstrass.Return
