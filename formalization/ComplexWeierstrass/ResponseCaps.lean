import ComplexWeierstrass.ResponseZoom

/-! Common ball and strip tests transferred to the translated heights on each short interval. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Return Past

variable {E : Set (PhaseTorus × ℝ)} {B S r : ℝ}

def window (b : ℝ) (V : PhaseTorus) (n : ℕ) (x : ℝ) := phaseShift^[n] (V + phaseOrbit b x)

def inside (b : ℝ) (V : PhaseTorus) (n : ℕ) (E : Set (PhaseTorus × ℝ)) :=
  {z : ℝ × ℝ | (window b V n z.1,z.2) ∈ E}

theorem window_meas (b : ℝ) (n : ℕ) :
    Measurable (fun z : PhaseTorus × ℝ => window b z.1 n z.2) := by
  have ct : Continuous (phaseOrbit b) := continuous_pi fun j =>
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  exact (phaseShift.continuous.iterate n).measurable.comp
    (measurable_fst.add (ct.measurable.comp measurable_snd))

theorem inside_meas (b : ℝ) (V : PhaseTorus) (n : ℕ) (me : MeasurableSet E) :
    MeasurableSet (inside b V n E) :=
  (((window_meas b n).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd) me

theorem fibre_value (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (n : ℕ) (x : ℝ) (E : Set (PhaseTorus × ℝ)) :
    fibre Fibres.length (inside b V n E) (valueAt b l V n) x =
      ((Fibres.length.restrict (Prod.mk (window b V n x) ⁻¹' E)).map
        (planar b l (window b V n x))).map (fun y => (l^n)⁻¹ • planar b l V x + y) := by
  have m : Measurable (fun y : Plane => (l^n)⁻¹ • planar b l V x + y) := measurable_const.add measurable_id
  rw [Measure.map_map m (measurable_planar ..)]
  unfold fibre
  congr 1
  funext u
  exact valueAt_zoom hb hl hl' V n x u

theorem translate_caps {σ : Measure Plane} (z : Plane) (ball : BallCap σ r B)
    (stripH : StripCap σ (2*r) S) :
    BallCap (σ.map (z+·)) r B ∧ StripCap (σ.map (z+·)) (2*r) S := by
  have m : Measurable (z+·) := measurable_const.add measurable_id
  constructor
  · intro y
    rw [Measure.map_apply m measurableSet_closedBall]
    refine (measure_mono ?_).trans (ball (y-z))
    intro w hw
    rw [mem_closedBall,dist_eq_norm,show w-(y-z) = z+w-y by abel,← dist_eq_norm]
    exact hw
  · intro a c h y
    rw [Measure.map_apply m (measurable_strip ..)]
    refine (measure_mono ?_).trans (stripH a c h (y-(frame a c z).2))
    intro w hw
    change |(frame a c w).2-(y-(frame a c z).2)| ≤ _
    rw [show (frame a c w).2-(y-(frame a c z).2) = (frame a c (z+w)).2-y by
      simp only [frame,Prod.fst_add,Prod.snd_add];ring]
    exact hw

def UniformCaps (b l : ℝ) (E : Set (PhaseTorus × ℝ)) (r B S : ℝ) :=
  ∀ W, let σ := (Fibres.length.restrict (Prod.mk W ⁻¹' E)).map (planar b l W)
       BallCap σ r B ∧ StripCap σ (2*r) S

theorem caps_inside (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (n : ℕ) (μ : Measure ℝ) (hc : UniformCaps b l E r B S) :
    Caps μ Fibres.length (inside b V n E) (valueAt b l V n) r B S := by
  apply ae_of_all
  intro x
  rw [fibre_value hb hl hl']
  exact translate_caps _ (hc _).1 (hc _).2

def points (b l : ℝ) (E : Set (PhaseTorus × ℝ)) (r B : ℝ) :=
  {z : PhaseTorus × ℝ | z ∈ E ∧
    (Fibres.length.map (planar b l z.1)).real (closedBall (planar b l z.1 z.2) (2*r)) ≤ B}

theorem points_meas (b l : ℝ) (me : MeasurableSet E) (r B : ℝ) :
    MeasurableSet (points b l E r B) :=
  me.inter (measurableSet_le (height_test_measurable ..) measurable_const)

theorem points_caps (b l : ℝ) (E : Set (PhaseTorus × ℝ)) (r B : ℝ)
    (cap : ∀ V, StripCap (imageLaw b l V (Prod.mk V ⁻¹' E)) (2*r) S) :
    UniformCaps b l (points b l E r B) r B S := by
  intro V σ
  let T := Prod.mk V ⁻¹' points b l E r B
  let f := planar b l V
  have mf := measurable_planar b l V
  constructor
  · intro y
    change ((Fibres.length.restrict T).map f) _ ≤ _
    rw [Measure.map_apply mf measurableSet_closedBall,Measure.restrict_apply (mf measurableSet_closedBall)]
    by_cases h : (f ⁻¹' closedBall y r ∩ T).Nonempty
    · obtain ⟨x,hx,hT⟩ := h
      have hh := (ENNReal.ofReal_toReal (measure_ne_top (Fibres.length.map f)
        (closedBall (f x) (2*r)))).symm.trans_le (ENNReal.ofReal_le_ofReal hT.2)
      rw [Measure.map_apply mf measurableSet_closedBall] at hh
      refine (measure_mono ?_).trans hh
      intro u hu
      refine mem_closedBall.mpr ((dist_triangle _ y _).trans ?_)
      rw [dist_comm y]
      exact (add_le_add (show dist (f u) y ≤ r from hu.1)
        (show dist (f x) y ≤ r from hx)).trans_eq (by ring)
    · rw [not_nonempty_iff_eq_empty.mp h,measure_empty]
      exact bot_le
  · intro a c h y
    have hh := cap V a c h y
    unfold imageLaw at hh
    change ((Fibres.length.restrict T).map f) _ ≤ _
    rw [Measure.map_apply mf (measurable_strip ..)] at hh ⊢
    have hT : T ⊆ Prod.mk V ⁻¹' E := fun _ hx => hx.1
    exact (Measure.restrict_mono hT (Measure.restrict_le_self : Fibres.length ≤ volume) _).trans hh

end ComplexWeierstrass.Response
