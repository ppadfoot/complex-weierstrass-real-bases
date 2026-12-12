import ComplexWeierstrass.ResponseGain

/-! A collision estimate for two-stage sampling, before any disintegration. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Slicing
open scoped ENNReal NNReal Topology

variable {r g B S L : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {A : Set (ℝ × ℝ)} {D : ℝ → Columns} {Y : ℝ × ℝ → Plane}

def samples (μ ν : Measure ℝ) (A : Set (ℝ × ℝ)) := (μ.prod ν).restrict A
instance (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (A : Set (ℝ × ℝ)) :
    IsFiniteMeasure (samples μ ν A) := by unfold samples; infer_instance

def model (D : ℝ → Columns) (Y : ℝ × ℝ → Plane) (x : ℝ × ℝ) : Point := (D x.1,Y x)

def fibre (ν : Measure ℝ) (A : Set (ℝ × ℝ)) (Y : ℝ × ℝ → Plane) (x : ℝ) :=
  (ν.restrict (Prod.mk x ⁻¹' A)).map (fun u => Y (x,u))

instance (ν : Measure ℝ) [IsFiniteMeasure ν] (A : Set (ℝ × ℝ)) (Y : ℝ × ℝ → Plane) (x : ℝ) :
    IsFiniteMeasure (fibre ν A Y x) := by unfold fibre; infer_instance

omit [IsProbabilityMeasure μ] in
theorem sample_integral (ma : MeasurableSet A) (md : Measurable D) (my : Measurable Y)
    {f : Point → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ z, f z ∂(samples μ ν A).map (model D Y)) =
      ∫⁻ x, ∫⁻ y, f (D x,y) ∂fibre ν A Y x ∂μ := by
  have mm : Measurable (model D Y) := (md.comp measurable_fst).prodMk my
  rw [lintegral_map mf mm,samples,← lintegral_indicator ma,
    lintegral_prod (A.indicator (fun x => f (model D Y x))) ((mf.comp mm).indicator ma).aemeasurable]
  refine lintegral_congr fun x => ?_
  have mk : Measurable (Prod.mk x : ℝ → ℝ × ℝ) := measurable_const.prodMk measurable_id
  have mf' : Measurable (fun y => f (D x,y)) := mf.comp (measurable_const.prodMk measurable_id)
  have my' : Measurable (fun u => Y (x,u)) := my.comp mk
  rw [fibre,lintegral_map mf' my',
    ← lintegral_indicator (mk ma)]
  refine lintegral_congr fun u => ?_
  by_cases h : (x,u) ∈ A
  · rw [indicator_of_mem h,indicator_of_mem (show u ∈ Prod.mk x ⁻¹' A from h)];rfl
  · rw [indicator_of_notMem h,indicator_of_notMem (show u ∉ Prod.mk x ⁻¹' A from h)]

def Caps (μ ν : Measure ℝ) (A : Set (ℝ × ℝ)) (Y : ℝ × ℝ → Plane) (r B S : ℝ) : Prop :=
  ∀ᵐ x ∂μ, BallCap (fibre ν A Y x) r B ∧ StripCap (fibre ν A Y x) (2*r) S

theorem sample_event (ma : MeasurableSet A) (md : Measurable D) (my : Measurable Y)
    (hr : 0 < r) (hg : 0 < g) (hs : 0 ≤ S) (hB : 0 ≤ B)
    (cap : Caps μ ν A Y r B S) (z : Point)
    (close : μ (D ⁻¹' ball z.1 g) ≤ ENNReal.ofReal L) (hl : 0 ≤ L) :
    (((samples μ ν A).map (model D Y)).prod directions) (event r z) ≤
      ENNReal.ofReal (B*L+(4*r/g)*S) := by
  let G := D ⁻¹' ball z.1 g
  let H := ENNReal.ofReal ((4*r/g)*S)
  rw [Measure.prod_apply (event_meas ..),
    sample_integral ma md my (measurable_measure_prodMk_left (event_meas ..))]
  refine le_trans (b:=∫⁻ x, G.indicator (fun _ => ENNReal.ofReal B) x + H ∂μ)
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [cap] with x hx
    have eq : (∫⁻ y, directions (Prod.mk (D x,y) ⁻¹' event r z) ∂fibre ν A Y x) =
        (directions.prod (fibre ν A Y x)) (matchSet (D x-z.1) z.2 r) := by
      exact fibre_event (κ:=ProbabilityTheory.Kernel.const Columns (fibre ν A Y x)) r z (D x)
    rw [eq]
    by_cases h : x ∈ G
    · rw [indicator_of_mem h]
      exact le_add_right (always hx.1 _ _)
    · apply le_add_left
      apply separated hr hg hx.2
      rwa [← dist_eq_norm,← not_lt,← mem_ball]
  · have mg : MeasurableSet G := md measurableSet_ball
    rw [lintegral_add_right _ measurable_const,lintegral_indicator mg,setLIntegral_const,
      lintegral_const,ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hB,measure_univ,mul_one]
    exact add_le_add (mul_le_mul_right close _) le_rfl



def similar (r : ℝ) (p : Param) :=
  {z : Point × Point | dist (output p z.2) (output p z.1) ≤ r}

theorem similar_meas (r : ℝ) (p : Param) : MeasurableSet (similar r p) := by
  unfold similar output move
  exact measurableSet_le (by fun_prop) measurable_const

theorem sample_pairs (ma : MeasurableSet A) (md : Measurable D) (my : Measurable Y)
    (hr : 0 < r) (hg : 0 < g) (hs : 0 ≤ S) (hB : 0 ≤ B)
    (cap : Caps μ ν A Y r B S)
    (close : ∀ z, μ (D ⁻¹' ball z g) ≤ ENNReal.ofReal L) (hl : 0 ≤ L) :
    let η := (samples μ ν A).map (model D Y)
    (∫ p, (η.prod η).real (similar r p) ∂directions) ≤ B*L+(4*r/g)*S := by
  intro η
  have mm : Measurable (model D Y) := (md.comp measurable_fst).prodMk my
  have mass : η univ ≤ 1 := by
    rw [show η = (samples μ ν A).map (model D Y) from rfl, Measure.map_apply mm MeasurableSet.univ,
      preimage_univ,samples,Measure.restrict_apply_univ]
    exact prob_le_one
  let T := {z : (Point × Point) × Param | z.1 ∈ similar r z.2}
  have mt : MeasurableSet T := by
    unfold T
    simp only [similar,mem_ofPred_eq,output,move]
    exact measurableSet_le (by fun_prop) measurable_const
  have m : Measurable (fun p => (η.prod η) (similar r p)) :=
    measurable_measure_prodMk_right mt
  have pp := (by positivity : 0 ≤ B*L+(4*r/g)*S)
  simp only [Measure.real_def]
  rw [integral_toReal m.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal pp)
  change (∫⁻ p, (η.prod η) ((fun x => (x,p)) ⁻¹' T) ∂directions) ≤ _
  rw [← Measure.prod_apply_symm mt,Measure.prod_apply mt,
    lintegral_prod _ (measurable_measure_prodMk_left mt).aemeasurable]
  refine le_trans (b:=∫⁻ _ : Point, ENNReal.ofReal (B*L+(4*r/g)*S) ∂η)
    (lintegral_mono ?_) (by rw [lintegral_const];exact mul_le_of_le_one_right' mass)
  intro x
  have h := sample_event ma md my hr hg hs hB cap x (close _) hl
  rw [Measure.prod_apply (event_meas ..)] at h
  exact h

end ComplexWeierstrass.Response
