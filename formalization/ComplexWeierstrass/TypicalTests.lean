import ComplexWeierstrass.PhaseSelection
import ComplexWeierstrass.RectangleDecay

/-! All tests needed for the finite-scale selection are ordinary
measurable events in phase and time. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Shear Return
open scoped ENNReal Topology ProbabilityTheory

variable {b l t h : ℝ} {P : Measure PhaseTorus} [IsProbabilityMeasure P]

theorem measurable_rectangle (b l r s : ℝ) :
    Measurable (fun p : PhaseTorus × ℝ => (rectangle b l p.1 p.2 r s).toReal) := by
  let F : PhaseTorus × ℝ → Plane := Function.uncurry (planar b l)
  have mf : Measurable F := Fibres.measurable_family b l measurable_id
  have E : MeasurableSet {p : (PhaseTorus × ℝ) × ℝ |
      dist p.2 p.1.2 ≤ r ∧ dist (F (p.1.1,p.2)) (F p.1) ≤ s} :=
    (measurableSet_le (measurable_snd.dist (measurable_snd.comp measurable_fst)) measurable_const).inter
      (measurableSet_le ((mf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).dist
        (mf.comp measurable_fst)) measurable_const)
  simp_rw [rectangle_identity]
  exact (measurable_measure_prodMk_left (ν:=volume) E).ennreal_toReal

theorem height_test_measurable (b l r : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measurable (fun p : PhaseTorus × ℝ => (ν.map (planar b l p.1)).real
      (closedBall (planar b l p.1 p.2) r)) := by
  let F : PhaseTorus × ℝ → Plane := Function.uncurry (planar b l)
  have mf : Measurable F := Fibres.measurable_family b l measurable_id
  have E : MeasurableSet {p : (PhaseTorus × ℝ) × ℝ | dist (F (p.1.1,p.2)) (F p.1) ≤ r} :=
    measurableSet_le ((mf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).dist
      (mf.comp measurable_fst)) measurable_const
  simp_rw [Measure.real_def,Measure.map_apply (measurable_planar ..) measurableSet_closedBall]
  exact (measurable_measure_prodMk_left (ν:=ν) E).ennreal_toReal

def checks (b l : ℝ) (W : Perturbation b l) (δ R ε L M a B J m p : ℝ) : Set (PhaseTorus × ℝ) :=
  {u | L ≤ valueMass b l u.1 u.2 p ∧
    outerMass b l u.1 u.2 ((7+2*(W.D+1))*p) ≤ M ∧
    a ≤ (rectangle b l u.1 u.2 (ε/2) p).toReal ∧
    (rectangle b l u.1 u.2 (4*R^(-δ)) (4*p)).toReal ≤ B ∧
    (rectangle b l u.1 u.2 (2*ε) (2*p*R⁻¹)).toReal ≤ J ∧
    m ≤ valueMass b l u.1 u.2 (p*(R⁻¹/8))}

theorem checks_meas (b l : ℝ) (W : Perturbation b l) (δ R ε L M a B J m p : ℝ) :
    MeasurableSet (checks b l W δ R ε L M a B J m p) := by
  refine (measurableSet_le measurable_const (height_test_measurable b l p Fibres.length)).inter ?_
  refine (measurableSet_le (height_test_measurable b l ((7+2*(W.D+1))*p)
    (volume.restrict (Icc (-1:ℝ) 2))) measurable_const).inter ?_
  refine (measurableSet_le measurable_const (measurable_rectangle b l (ε/2) p)).inter ?_
  refine (measurableSet_le (measurable_rectangle b l (4*R^(-δ)) (4*p)) measurable_const).inter ?_
  exact (measurableSet_le (measurable_rectangle b l (2*ε) (2*p*R⁻¹)) measurable_const).inter
    (measurableSet_le measurable_const (height_test_measurable b l (p*(R⁻¹/8)) Fibres.length))

theorem select_checks (W : Perturbation b l) (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    {δ R ε L M a B J m : ℝ} {n : ℕ}
    (H : 31/32 ≤ (P.prod Fibres.length).real (checks b l W δ R ε L M a B J m ((b*l)⁻¹^n))) :
    ∃ (U : PhaseTorus) (G : Set ℝ), MeasurableSet G ∧ G ⊆ Icc (0:ℝ) 1 ∧ 1/2 ≤ volume.real G ∧
      ∀ x ∈ G, admissible b l W δ R ε L M a B J m U n x := by
  obtain ⟨U,G,mg,sub,big,h⟩ := shift_select W erg inv n (checks_meas ..) H
  refine ⟨U,G,mg,sub,big,fun x hx => ?_⟩
  obtain ⟨⟨low,up,h₁,h₂,h₃,_⟩,hz⟩ := h x hx
  exact ⟨low,up,h₁,h₂,h₃,hz.trans (measureReal_mono fun _ hw => hw.2.2.2.2.2)⟩

theorem height_decay (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    {u : ℕ → ℝ} (hu : Decay u h) (hh : 0 < h) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : Fibres.length ≤ ν) (ac : ν ≪ volume) :
    ∀ᵐ V ∂P, ∀ᵐ x ∂Fibres.length,
      Decay (fun n => (ν.map (planar b l V)).real (closedBall (planar b l V x) (u n)))
        (h*exponent P b l) := by
  filter_upwards [exact_height hb hl hl' erg inv] with V hV
  have hm : AEMeasurable (planar b l V) ν := (measurable_planar b l V).aemeasurable
  apply hν.absolutelyContinuous.ae_le
  filter_upwards [ae_of_ae_map hm (hV ν ac),
    ae_of_ae_map (μ:=ν) hm (Takagi.ae_positive_balls (ν.map (planar b l V)))] with x hx hp
  exact hu.ball hh hx (fun r hr => (hp r hr).trans_le (measure_mono ball_subset_closedBall))

end ComplexWeierstrass.Past
