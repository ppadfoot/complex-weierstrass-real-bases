import ComplexWeierstrass.ResponseDraw

/-! Simultaneous phase and time selection for a two-stage sample. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

theorem section_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {E : Set (X × Y)} (me : MeasurableSet E) {u : ℝ} (hu : 0 ≤ u) :
    u*(1-μ.real {x | 1-u ≤ ν.real (Prod.mk x ⁻¹' E)}) ≤ 1-(μ.prod ν).real E := by
  let B := {x | 1-u ≤ ν.real (Prod.mk x ⁻¹' E)}
  have mb : MeasurableSet B :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left me).ennreal_toReal
  let f (x : X) := ν.real (Prod.mk x ⁻¹' Eᶜ)
  have hs : Bᶜ ⊆ {x | u ≤ f x} := by
    intro x hx
    have h : ¬1-u ≤ ν.real (Prod.mk x ⁻¹' E) := hx
    unfold f
    rw [mem_ofPred_eq,preimage_compl,probReal_compl_eq_one_sub (measurable_prodMk_left me)]
    linarith
  have hg := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    (section_integrable (μ:=μ) (ν:=ν) me.compl) u
  rw [← section_mean me.compl,probReal_compl_eq_one_sub me] at hg
  have hh := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) hs) hu).trans hg
  rwa [probReal_compl_eq_one_sub mb] at hh

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {E F Q : Set Base}

def trial (b l : ℝ) (c : ℂ) (n : ℕ) (E F : Set Base) :=
  ready b n E ∩ fine b l c n F

theorem choose (hb : 1 < b) (l : ℝ) (hc : complexPhaseGroup c = phaseGroup b)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (n : ℕ) (me : MeasurableSet E) (mf : MeasurableSet F) (mq : MeasurableSet Q)
    (sub : F ⊆ univ ×ˢ Icc (b^n)⁻¹ 1)
    (e : 1023/1024 ≤ (P.prod Fibres.length).real E)
    (f : 1023/1024 ≤ (P.prod Fibres.length).real F)
    (q : 1023/1024 ≤ (P.prod Fibres.length).real Q)
    {R : Set PhaseTorus} (hR : 31/32 ≤ P.real R) :
    ∃ V ∈ R, ∃ J : Set ℝ, MeasurableSet J ∧ 7/8 ≤ Fibres.length.real J ∧
      ∀ x ∈ J, (V,x) ∈ Q ∧
        7/8 ≤ draws.real (Prod.mk (V,x) ⁻¹' trial b l c n E F) := by
  let μ := P.prod Fibres.length
  let T := trial b l c n E F
  have mt : MeasurableSet T := (ready_meas b n me).inter (fine_meas b l c n mf)
  have large : 511/512 ≤ (μ.prod draws).real T := by
    have h := real_inter_bound (μ:=μ.prod draws) (ready_meas b n me) (fine_meas b l c n mf)
    have h₁ : (μ.prod draws).real (ready b n E) = μ.real E :=
      congrArg ENNReal.toReal (ready_mass b erg inv n me)
    have h₂ : (μ.prod draws).real (fine b l c n F) = μ.real F :=
      congrArg ENNReal.toReal (fine_mass hb l hc inv n mf sub)
    rw [h₁,h₂] at h
    exact le_trans (by unfold μ;linarith) h
  let A := {z : Base | 7/8 ≤ draws.real (Prod.mk z ⁻¹' T)}
  have ma : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left mt).ennreal_toReal
  have H := section_bound (μ:=μ) (ν:=draws) mt (show (0:ℝ) ≤ 1/8 by norm_num)
  rw [show (1:ℝ)-1/8=7/8 by norm_num] at H
  have H' : 63/64 ≤ μ.real A := by unfold A;linarith
  have h : 31/32 ≤ μ.real (Q ∩ A) :=
    le_trans (by change 31/32 ≤ μ.real Q + μ.real A - 1;unfold μ at *;linarith)
      (real_inter_bound mq ma)
  have h₁ := section_choice (μ:=P) (ν:=Fibres.length) MeasurableSet.univ
    (by rw [probReal_univ];norm_num) (mq.inter ma) h
  rw [univ_inter] at h₁
  let B := {V | 7/8 ≤ Fibres.length.real (Prod.mk V ⁻¹' (Q ∩ A))}
  have mb : MeasurableSet B :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left (mq.inter ma)).ennreal_toReal
  by_contra contra
  have hs : R ⊆ Bᶜ := fun V hV hv =>
    contra ⟨V,hV,_,measurable_prodMk_left (mq.inter ma),hv,fun _ hx => hx⟩
  have h₂ := measureReal_mono (μ:=P) hs
  rw [probReal_compl_eq_one_sub mb] at h₂
  unfold B at h₂
  linarith

end ComplexWeierstrass.Response
