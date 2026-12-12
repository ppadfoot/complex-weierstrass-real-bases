import ComplexWeierstrass.BoundaryChoice
import ComplexWeierstrass.BoundaryLinear
import ComplexWeierstrass.ResponseFavour

/-! Transferring relative mass to actual pairs on the selected cell. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {V : PhaseTorus} {Z : Plane} {D J R C r s w : ℝ} {act : Param → PhaseTorus}
  {m : ℕ} {E : Set Base} {μ : Measure ℝ} [IsProbabilityMeasure μ] {y : Plane}

def coarse (b l : ℝ) (V : PhaseTorus) (y : Plane) (m : ℕ) (R : ℝ) :=
  (Fibres.length.map (planar b l V)).real (closedBall y (R*l^m))

def Fine (b l : ℝ) (m : ℕ) (r s C : ℝ) := valid b l (l^m) (b^m)⁻¹ r s C

def positiveHits (b l : ℝ) (V : PhaseTorus) (act : Param → PhaseTorus) (m : ℕ)
    (η : Measure ℝ) (y : Plane) (J r s R w : ℝ) :=
  {p : Param | ‖p‖ ≤ 2 ∧ w ≤ η.real (localHits (planar b l V)
      (planar b l (V+act p)) y ((J+1)*l^m) (l^m*(r/8)) (s*coarse b l V y m R))}

def UniformScale (b l J : ℝ) :=
  ∀ (V : PhaseTorus) (m : ℕ) (z : ℝ × ℝ), z.2 ∈ Icc (0:ℝ) 1 →
    dist (planar b l V (pointAt b m z)) (planar b l V z.1) ≤ J*l^m

theorem uniformScale (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) :
    ∃ J : ℝ, 0 < J ∧ UniformScale b l J := by
  obtain ⟨J,pj,H⟩ := uniform_scale_bound hb hl hl'
  refine ⟨J,pj,fun V m z hz => ?_⟩
  have h := pointAt_dist (zero_lt_one.trans hb) m (z:=z) hz
  rw [Real.dist_eq] at h
  exact max_le (H V m _ _ h) (H (offset V) m _ _ h)

theorem contains_coarse (pl : 0 < l) (hr : r ≤ 1) (hi : ‖Z‖ ≤ D)
    (H : ShearAt b l V Z act (l^m) (r/8)) {p : Param} (hp : ‖p‖ ≤ 2)
    (hC : R+(J+1)+2*(2*D+1) ≤ C)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : dist (planar b l V x) y ≤ (J+1)*l^m) :
    coarse b l V y m R ≤ ballMass b l (V+act p,x) (C*l^m) := by
  have pn := pow_pos pl m
  have diff := shear_size pn hr hi H hp
  unfold coarse ballMass
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [Measure.map_apply (measurable_planar ..) measurableSet_closedBall,
    Measure.map_apply (measurable_planar ..) measurableSet_closedBall,Fibres.length,
    Measure.restrict_apply (measurable_planar _ _ _ measurableSet_closedBall),
    Measure.restrict_apply (measurable_planar _ _ _ measurableSet_closedBall)]
  apply measure_mono
  intro u hu
  refine ⟨mem_closedBall.mpr ?_,hu.2⟩
  have h := (dist_triangle_right _ _ y).trans
    (add_le_add (show dist (planar b l V u) y ≤ R*l^m from hu.1) hy)
  change dist (planar b l (V+act p) u) (planar b l (V+act p) x) ≤ C*l^m
  refine (dist_triangle4_left (planar b l V u) (planar b l V x) _ _).trans ?_
  have h₁ := diff u hu.2
  have h₂ := diff x hx
  rw [dist_comm] at h₁ h₂
  linarith [mul_le_mul_of_nonneg_right hC pn.le]

theorem many_hits (hb : 1 < b) (pl : 0 < l) (pw : 0 < w) (ps : 0 < s) (hr : r ≤ 1)
    (hi : ‖Z‖ ≤ D) (H : ShearAt b l V Z act (l^m) (r/8)) (cont : Continuous act)
    (hC : R+(J+1)+2*(2*D+1) ≤ C) (scale : UniformScale b l J)
    (me : MeasurableSet E) (sub : E ⊆ univ ×ˢ Icc (0:ℝ) 1)
    (tube : ∀ᵐ x ∂μ, dist (planar b l V x) y ≤ l^m)
    (many : ∀ᵐ x ∂μ, 2*w ≤ draws.real
      (Prod.mk (V,x) ⁻¹' joint b act m E (Fine b l m r s C))) :
    w ≤ directions.real (positiveHits b l V act m
        ((samples μ Fibres.length (inside b V m E)).map (pointAt b m)) y J r s R w) := by
  have mf : MeasurableSet (Fine b l m r s C) := valid_meas ..
  have mt := (ready_meas b m me).inter (changed_meas b cont m mf)
  refine (many_at pw mt many).trans (measureReal_mono ?_)
  intro p hp
  refine ⟨hp.1,hp.2.trans ?_⟩
  have hm := hits_meas (measurable_planar b l V) (measurable_planar b l (V+act p))
    y ((J+1)*l^m) (l^m*(r/8)) (s*coarse b l V y m R)
  rw [Measure.real_def,Measure.real_def,Measure.map_apply (pointAt_meas ..) hm,samples,
    Measure.restrict_apply (pointAt_meas _ _ hm)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae tube] with z hz
  rintro ⟨hE,hF⟩
  have pb := zero_lt_one.trans hb
  have hu : pointAt b m z ∈ Icc (0:ℝ) 1 := ⟨le_trans
    (by positivity : 0 ≤ (b^m)⁻¹) hF.1.1,hF.1.2⟩
  have hy : dist (planar b l V (pointAt b m z)) y ≤ (J+1)*l^m :=
    (dist_triangle _ (planar b l V z.1) _).trans
      ((add_le_add (scale V m z (sub hE).2) hz).trans_eq (by ring))
  have h := contains_coarse pl hr hi H hp.1 hC hu hy
  exact ⟨⟨hu,hy,(mul_le_mul_of_nonneg_left h ps.le).trans hF.2⟩,hE⟩

end ComplexWeierstrass.Boundary
