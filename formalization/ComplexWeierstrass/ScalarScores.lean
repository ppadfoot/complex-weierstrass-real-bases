import ComplexWeierstrass.Simultaneous
import Weierstrass.MainTheorem

/-! Uniform one-coordinate tests for arbitrary real bases. The real
project supplies the two algebraic cases and the transcendental case. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

local instance (b : ℝ) : MeasurableSpace (phaseGroup b) := borel _
local instance (b : ℝ) : BorelSpace (phaseGroup b) := ⟨rfl⟩

theorem scalar_anchor {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) :
    AnchoredEstimate b l 1 := by
  by_cases ht : Transcendental ℤ b
  · exact anchoredEstimate_transcendental hb hl hl' ht
  have bp := zero_lt_one.trans hb
  obtain ⟨E⟩ := primitiveEquation_nonempty bp.ne' (show IsAlgebraic ℤ b from of_not_not ht)
  rcases lt_or_ge (E.p:ℝ) (b*l) with h|h
  · exact E.conjugate_anchored hb hl hl' h Descent.all_differentiation_rules
  · have bg : 1 < b*l := (inv_lt_iff_one_lt_mul₀' bp).mp hl
    have p2 : 1 < E.p := by exact_mod_cast bg.trans_le h
    exact Branch.branching_anchored hb hl hl' E p2 h

def stripTimes (b l : ℝ) (V : PhaseTorus) (t : ℝ) :=
  {u | u ∈ Icc (-1:ℝ) 1 ∧ |circleIncrement b l V u| ≤ t}

private def testBand (b l r : ℝ) (V : PhaseTorus) (u : ℝ) :=
  max 0 (min 1 (2-|circleIncrement b l V (cropTime u)|/r))

private def testIntegral (b l r : ℝ) (V : PhaseTorus) :=
  ∫ u in Icc (-1:ℝ) 1, testBand b l r V u

private theorem contBand {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (r : ℝ) :
    Continuous (Function.uncurry (testBand b l r)) :=
  continuous_const.max (continuous_const.min (continuous_const.sub
    ((continuous_cropped_increment hb hl hl').abs.div_const _)))

set_option maxHeartbeats 600000 in
private theorem sandwichBand {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (r : ℝ) (hr : 0 < r) (V : PhaseTorus) :
    volume (stripTimes b l V r) ≤ ENNReal.ofReal (testIntegral b l r V) ∧
    ENNReal.ofReal (testIntegral b l r V) ≤ volume (stripTimes b l V (2*r)) := by
  let I := Icc (-1:ℝ) 1
  let μ := volume.restrict I
  let F (u : ℝ) := |circleIncrement b l V (cropTime u)|
  have hF : Measurable F := by
    have H := (continuous_cropped_increment hb hl hl').comp
      (show Continuous (fun x : ℝ => (V,x)) from continuous_const.prodMk continuous_id)
    simpa only [F,Function.comp_def] using H.abs.measurable
  have iden (t : ℝ) : μ {u | F u ≤ t} = volume (stripTimes b l V t) := by
    unfold μ
    rw [Measure.restrict_apply (measurableSet_le hF measurable_const)]
    congr 1
    ext x
    rw [Set.mem_inter_iff,and_comm]
    by_cases h : x ∈ I
    · change (x ∈ I ∧ F x ≤ t) ↔ x ∈ I ∧ _
      simp only [F,cropTime,min_eq_left h.2,max_eq_right h.1]
    · exact iff_of_false (fun h' => h h'.1) (fun h' => h h'.1)
  have hc : Continuous (testBand b l r V) := by
    have H := (contBand hb hl hl' r).comp
      (show Continuous (fun x : ℝ => (V,x)) from continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def,Function.uncurry_def] using H
  have hi : Integrable (testBand b l r V) μ := hc.continuousOn.integrableOn_compact isCompact_Icc
  rw [← iden r,← iden (2*r)]
  exact smooth_test μ hr F hF (testBand b l r V) hi (fun _ => rfl)

theorem scalar_scores {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (C : ℝ) (hC : 0 < C) (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    ∃ q : ℕ, 0 < q ∧ ∃ f : C(PhaseTorus,ℝ),
      (∀ V, volume (stripTimes b l V (C*l^q)) ≤ ENNReal.ofReal (Real.exp (-f V)/4)) ∧
      ∀ ω : PhaseTorus, q*u*(-Real.log l) ≤ ∫ z : phaseGroup b, f (ω+z.val) ∂phaseHaar b := by
  refine score_test hb hl hl' (stripTimes b l) (testIntegral b l)
    (fun r => continuous_parametric_integral_of_continuous
      (μ := volume) (contBand hb hl hl' r) isCompact_Icc)
    (sandwichBand hb hl hl') ?_ ?_ C hC u hu hu1
  · intro r hr V
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    refine (sandwichBand hb hl hl' r hr V).2.trans ((measure_mono
      (show stripTimes b l V (2*r) ⊆ Icc (-1:ℝ) 1 from fun _ hx => hx.1)).trans_eq ?_)
    rw [Real.volume_Icc]
    norm_num
  · intro D hD h hh hh' ε hε
    have hl₀ := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
    have trend : Tendsto (fun q : ℕ => l^q) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hl₀.le hl',
        .of_forall (fun q => pow_pos hl₀ q)⟩
    have high := (scalar_anchor hb hl hl' h hh hh' 1 D one_pos hD).comp trend
    filter_upwards [high.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hε))] with q hq
    intro ω
    exact (le_iSup (fun v : PhaseTorus => phaseHaar b {z : phaseGroup b |
      ENNReal.ofReal ((l^q)^h) < volume (stripTimes b l (v+z.val) (D*l^q))}) ω).trans hq.le

end ComplexWeierstrass.Transfer
