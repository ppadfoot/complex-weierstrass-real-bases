import ComplexWeierstrass.ResponseDimension

/-! Controlling derivative columns within a coarse height tube by thickening in the time coordinate. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Slicing
open scoped ENNReal NNReal Topology

variable {a e r g B S : ℝ} {μ : Measure Plane} [IsFiniteMeasure μ]

variable {h J p M : ℝ} {D : ℝ → Columns} {F : ℝ → Plane} {G : Set ℝ}

def tube (F : ℝ → Plane) (y : Plane) (p : ℝ) (G : Set ℝ) :=
  G ∩ F ⁻¹' closedBall y p

def cluster (D : ℝ → Columns) (z : Columns) (g : ℝ) (G : Set ℝ) :=
  G ∩ D ⁻¹' ball z g

theorem wide_unit (hh : 0 < h) (hh' : h ≤ 1/2) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal h ≤ Fibres.length (closedBall x h) := by
  rw [Fibres.length,Measure.restrict_apply measurableSet_closedBall,Real.closedBall_eq_Icc]
  by_cases h₁ : x ≤ 1/2
  · have hs : Icc x (x+h) ⊆ Icc (x-h) (x+h) ∩ Icc (0:ℝ) 1 :=
      subset_inter (Icc_subset_Icc (by linarith) le_rfl) (Icc_subset_Icc hx.1 (by linarith))
    exact (le_of_eq (by rw [Real.volume_Icc];congr 1;ring)).trans (measure_mono hs)
  · have hs : Icc (x-h) x ⊆ Icc (x-h) (x+h) ∩ Icc (0:ℝ) 1 :=
      subset_inter (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) hx.2)
    exact (le_of_eq (by rw [Real.volume_Icc];congr 1;ring)).trans (measure_mono hs)

theorem cluster_mass (md : Measurable D) (mf : Measurable F) (mg : MeasurableSet G)
    (sub : G ⊆ Icc (0:ℝ) 1) (hh : 0 < h) (hh' : h ≤ 1/2)
    (osc : ∀ x ∈ G, ∀ u ∈ Icc (0:ℝ) 1, dist u x ≤ h → dist (D u) (D x) ≤ g)
    (rect : ∀ x ∈ G, Fibres.length (tube F (F x) (2*p) (closedBall x (2*h))) ≤ ENNReal.ofReal J)
    (spread : ∀ x ∈ G, Fibres.length (D ⁻¹' ball (D x) (3*g)) ≤ ENNReal.ofReal M)
    (y : Plane) (z : Columns) :
    ENNReal.ofReal h * Fibres.length (cluster D z g (tube F y p G)) ≤
      ENNReal.ofReal J * ENNReal.ofReal M := by
  let A := cluster D z g (tube F y p G)
  have ma : MeasurableSet A := (mg.inter (mf measurableSet_closedBall)).inter (md measurableSet_ball)
  let B := D ⁻¹' ball z (2*g) ∩ Icc (0:ℝ) 1
  have mb : MeasurableSet B := (md measurableSet_ball).inter measurableSet_Icc
  by_cases hn : A.Nonempty
  · obtain ⟨w,⟨hw,_⟩,hw'⟩ := hn
    have cap : Fibres.length B ≤ ENNReal.ofReal M := by
      refine (measure_mono ?_).trans (spread w hw)
      intro u hu
      exact mem_ball.mpr ((dist_triangle_right _ _ z).trans_lt
        (by linarith [show dist (D u) z < 2*g from hu.1,show dist (D w) z < g from hw']))
    let E := {q : ℝ × ℝ | q.1 ∈ A ∧ q.2 ∈ B ∧ dist q.2 q.1 ≤ h}
    have me : MeasurableSet E := (measurable_fst ma).inter ((measurable_snd mb).inter
      (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const))
    refine le_trans (b:=(Fibres.length.prod Fibres.length) E) ?_ ?_
    · rw [Measure.prod_apply me]
      change _ * Fibres.length A ≤ _
      rw [← setLIntegral_const,← lintegral_indicator ma]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        refine (wide_unit hh hh' (sub hx.1.1)).trans ?_
        change volume.restrict (Icc (0:ℝ) 1) _ ≤ volume.restrict (Icc (0:ℝ) 1) _
        rw [Measure.restrict_apply measurableSet_closedBall,
          Measure.restrict_apply (measurable_prodMk_left me)]
        apply measure_mono
        intro u hu
        refine ⟨⟨hx,⟨?_,hu.2⟩,hu.1⟩,hu.2⟩
        exact mem_ball.mpr ((dist_triangle _ (D x) _).trans_lt
          (by linarith [osc x hx.1.1 u hu.2 hu.1,show dist (D x) z < g from hx.2]))
      · rw [indicator_of_notMem hx];exact zero_le
    · rw [Measure.prod_apply_symm me]
      refine le_trans (b:=∫⁻ u, B.indicator (fun _ => ENNReal.ofReal J) u ∂Fibres.length) ?_ ?_
      · refine lintegral_mono fun u => ?_
        let S := (fun x => (x,u)) ⁻¹' E
        change Fibres.length S ≤ _
        rcases Set.eq_empty_or_nonempty S with hs|⟨x,hx⟩
        · rw [hs,measure_empty];exact zero_le
        rw [indicator_of_mem hx.2.1]
        refine (measure_mono ?_).trans (rect x hx.1.1.1)
        intro v hv
        refine ⟨mem_closedBall.mpr ((dist_triangle_left _ _ u).trans ?_),
          mem_closedBall.mpr ((dist_triangle_right _ _ y).trans ?_)⟩
        · rw [two_mul];exact add_le_add hv.2.2 hx.2.2
        · rw [two_mul];exact add_le_add hv.1.1.2 hx.1.1.2
      · rw [lintegral_indicator mb,setLIntegral_const]
        exact mul_le_mul_right cap _
  · change _ * Fibres.length A ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty,mul_zero]
    exact zero_le

end ComplexWeierstrass.Response
