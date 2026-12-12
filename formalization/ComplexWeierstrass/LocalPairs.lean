import ComplexWeierstrass.LargeBalls

/-! A localized obstruction to a small return exponent at a finite scale.
The comparison uses unperturbed coarse masses and perturbed fine masses. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Set Metric Transfer Shear
open scoped ENNReal Topology ProbabilityTheory

variable {b l R r d m M u : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

def localHits (f g : ℝ → Plane) (y : Plane) (d r m : ℝ) :=
  {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧ dist (f x) y ≤ d ∧
    m ≤ (Fibres.length.map g).real (closedBall (g x) r)}

theorem local_pairs {f g : ℝ → Plane} (mf : Measurable f) (mg : Measurable g)
    {y : Plane} {a : ℝ} (hr : 0 < r) (hm : 0 < m)
    (diff : ∀ x ∈ Icc (0:ℝ) 1, dist (g x) (f x) ≤ a) :
    (μ.real (localHits f g y d r m))^2*m ≤
      (Fibres.length.map f).real (closedBall y (d+2*a+r)) *
        (μ.prod μ).real (nearPairs g (4*r)) := by
  let S := closedBall y (d+a+r)
  have he : (Fibres.length.map g).real S ≤
      (Fibres.length.map f).real (closedBall y (d+2*a+r)) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [Measure.map_apply mg measurableSet_closedBall,Measure.map_apply mf measurableSet_closedBall,
      Fibres.length,Measure.restrict_apply (mg measurableSet_closedBall),
      Measure.restrict_apply (mf measurableSet_closedBall)]
    apply measure_mono
    intro x hx
    refine ⟨mem_closedBall.mpr ((dist_triangle _ (g x) _).trans ?_),hx.2⟩
    rw [dist_comm (f x)]
    have hx' : dist (g x) y ≤ d+a+r := hx.1
    linarith [diff x hx.2]
  refine (mass_forces_pairs (ν:=Fibres.length.map g) (S:=S) mg (fun _ hx => hx.1) hr hm
    ?_).trans (mul_le_mul_of_nonneg_right he measureReal_nonneg)
  intro x hx
  refine ⟨hx.2.2,fun w hw => mem_closedBall.mpr ?_⟩
  exact (dist_triangle4 w (g x) (f x) y).trans
    (by linarith [mem_closedBall.mp hw,diff x hx.1,hx.2.1])

theorem perturbation_size (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (U : PhaseTorus) (n : ℕ) (z : group b)
    (err : curvature (b*l)⁻¹ * b⁻¹^n ≤ 1) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let q := (b*l)⁻¹
    dist (planar b l (phaseShift^[n] (U+z.val)) x) (planar b l (phaseShift^[n] U) x) ≤
      q^n * (speed q + 1) := by
  intro q
  have h₀ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hn := pow_pos (inv_pos.mpr (zero_lt_one.trans h₀)) n
  let Z := vector b l U 0 z
  have hh : ‖q^n • (x • Z)‖ ≤ q^n * speed q := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hn.le,Real.norm_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg Z) hx.2).trans
      (vector_bounds hb hl hl' U z 0 0).1) hn.le
  rw [shift_delay (zero_lt_one.trans hb).ne',dist_eq_norm]
  refine (norm_le_norm_sub_add _ (q^n • (x • Z))).trans ?_
  exact (add_le_add ((delayed_error hb hl hl' U n z hx).trans
    (mul_le_mul_of_nonneg_left err hn.le)) hh).trans_eq (by ring)

def favoured (b l : ℝ) (U : PhaseTorus) (n : ℕ) (μ : Measure ℝ)
    (y : Plane) (d r m u : ℝ) :=
  {z : group b | u ≤ μ.real (localHits (planar b l (phaseShift^[n] U))
    (planar b l (phaseShift^[n] (U+z.val))) y d r m)}

theorem coarse_fine (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (U : PhaseTorus) (n : ℕ) (y : Plane)
    (err : curvature (b*l)⁻¹ * b⁻¹^n ≤ 1) (hr : 0 < r) (hm : 0 < m) (hu : 0 < u)
    (coarse : (Fibres.length.map (planar b l (phaseShift^[n] U))).real
      (closedBall y (d+2*((b*l)⁻¹^n * (speed (b*l)⁻¹+1))+r)) ≤ M) :
    (u^2*m) * (law b).real (favoured b l U n μ y d r m u) ≤
      M * (∫ z : group b, (μ.prod μ).real
        (nearPairs (planar b l (phaseShift^[n] (U+z.val))) (4*r)) ∂law b) := by
  have hM := measureReal_nonneg.trans coarse
  let F (z : group b) := (μ.prod μ).real (nearPairs (planar b l (phaseShift^[n] (U+z.val))) (4*r))
  have hi : Integrable F (law b) := Integrable.of_bound
    (nearPairs_measurable b l U n (4*r) μ).aestronglyMeasurable ((μ.prod μ).real univ)
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _))
  have hs : favoured b l U n μ y d r m u ⊆ {z | u^2*m ≤ M*F z} := by
    intro z hz
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hz 2) hm.le).trans ?_
    exact (local_pairs (μ:=μ) (measurable_planar ..) (measurable_planar ..) hr hm
      (perturbation_size hb hl hl' U n z err)).trans (mul_le_mul_of_nonneg_right coarse measureReal_nonneg)
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ =>
    mul_nonneg hM measureReal_nonneg) (hi.const_mul M) (u^2*m)
  rw [integral_const_mul] at h
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity : 0 ≤ u^2*m)).trans h

end ComplexWeierstrass.Past
