import ComplexWeierstrass.BoundaryDraw

/-! Select a phase and a positive length section with both tests. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {E F Q : Set Base}
  {act : Param → PhaseTorus} {w : ℝ}

def joint (b : ℝ) (act : Param → PhaseTorus) (m : ℕ) (E F : Set Base) :=
  ready b m E ∩ changed b act m F

theorem choice (hb : 1 < b) (cont : Continuous act) (ha : ∀ p, act p ∈ phaseGroup b)
    (erg : Ergodic phaseShift P)
    (inv : ∀ v : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+v.val) P P)
    (n : ℕ) (me : MeasurableSet E) (mf : MeasurableSet F) (mq : MeasurableSet Q)
    (sub : F ⊆ univ ×ˢ Icc (b^n)⁻¹ 1) (pw : 0 < w)
    (e : 1-w ≤ (P.prod Fibres.length).real E)
    (f : 32*w ≤ (P.prod Fibres.length).real F)
    (q : 1-w ≤ (P.prod Fibres.length).real Q)
    {G : Set PhaseTorus} (hG : 1-w ≤ P.real G) :
    ∃ V ∈ G, ∃ U : Set ℝ, MeasurableSet U ∧ U ⊆ Icc (0:ℝ) 1 ∧ w ≤ volume.real U ∧
      ∀ x ∈ U, (V,x) ∈ Q ∧
        2*w ≤ draws.real (Prod.mk (V,x) ⁻¹' joint b act n E F) := by
  let μ := P.prod Fibres.length
  let T := joint b act n E F
  have mt : MeasurableSet T := (ready_meas b n me).inter (changed_meas b cont n mf)
  have large : 2*(8*w) ≤ (μ.prod draws).real T := by
    have h := real_inter_bound (μ:=μ.prod draws) (ready_meas b n me) (changed_meas b cont n mf)
    have h₁ : (μ.prod draws).real (ready b n E) = μ.real E :=
      congrArg ENNReal.toReal (ready_mass b erg inv n me)
    have h₂ : (μ.prod draws).real (changed b act n F) = μ.real F :=
      congrArg ENNReal.toReal (changed_mass hb cont ha inv n mf sub)
    rw [h₁,h₂] at h
    exact le_trans (by unfold μ;linarith) h
  let A := {z : Base | 8*w ≤ draws.real (Prod.mk z ⁻¹' T)}
  have ma : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left mt).ennreal_toReal
  have H : 8*w ≤ μ.real A := positive_sections mt (by positivity) large
  have h : 2*(2*w) ≤ μ.real (Q ∩ A) :=
    le_trans (by change 2*(2*w) ≤ μ.real Q + μ.real A - 1;unfold μ at *;linarith)
      (real_inter_bound mq ma)
  let B := {V | 2*w ≤ Fibres.length.real (Prod.mk V ⁻¹' (Q ∩ A))}
  have mb : MeasurableSet B :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left (mq.inter ma)).ennreal_toReal
  have hB : 2*w ≤ P.real B := positive_sections (mq.inter ma) (by positivity) h
  obtain ⟨V,hV,hv⟩ : ∃ V ∈ G, V ∈ B := by
    by_contra! contra
    have h₂ := measureReal_mono (μ:=P) (show G ⊆ Bᶜ from contra)
    rw [probReal_compl_eq_one_sub mb] at h₂
    linarith
  have mm := measurable_prodMk_left (x:=V) (mq.inter ma)
  change 2*w ≤ Fibres.length.real _ at hv
  rw [Fibres.length,Measure.real_def,Measure.restrict_apply mm] at hv
  refine ⟨V,hV,_,mm.inter measurableSet_Icc,inter_subset_right,le_trans (by linarith : w ≤ 2*w) hv,?_⟩
  intro x hx
  exact ⟨hx.1.1,le_trans (by linarith : 2*w ≤ 8*w) hx.1.2⟩

end ComplexWeierstrass.Boundary
