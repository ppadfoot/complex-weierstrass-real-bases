import ComplexWeierstrass.ConjugateDigits

/-! Uniform lower second moments from compactness and full support of Haar measure. -/
noncomputable section
namespace ComplexWeierstrass.Conjugate
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer Filter
open scoped ENNReal NNReal Topology

variable {c : ℂ} {b l d r M : ℝ}

open Noise
variable {J : Finset ℂ}

theorem compact_spread {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (F : PhaseTorus → X → ℝ) (hf : Continuous (Function.uncurry F))
    (hne : ∀ V y, ∃ z, F V z ≠ y) :
    ∃ D v : ℝ, 0 < D ∧ 0 < v ∧ (∀ V z, |F V z| ≤ D) ∧ ∀ V, scale (2*D) v μ (F V) := by
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let D := |K|+1
  have hp : 0 < D := by unfold D;positivity
  have bd (V : PhaseTorus) (z : X) : |F V z|+1 ≤ D :=
    add_le_add_left ((hK (V,z) (mem_univ _)).trans (le_abs_self K)) _
  have bound (V : PhaseTorus) (z : X) : |F V z| ≤ D := by linarith [bd V z]
  let g (p : PhaseTorus × ℝ) (z : X) := (F p.1 z-p.2)^2
  have hg : Continuous (Function.uncurry g) :=
    ((hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
      (continuous_snd.comp continuous_fst)).pow _
  let f (p : PhaseTorus × ℝ) := ∫ z, g p z ∂μ
  have cf : Continuous f := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ:=μ) hg isCompact_univ)
  have pf (p : PhaseTorus × ℝ) : 0 < f p := by
    obtain ⟨z,hz⟩ := hne p.1 p.2
    have H : Continuous (g p) := hg.comp (continuous_const.prodMk continuous_id)
    exact integral_pos_of_integrable_nonneg_nonzero H (integrate H)
      (fun _ => sq_nonneg _) (x:=z) (pow_ne_zero _ (sub_ne_zero.mpr hz))
  have hs : (univ ×ˢ Icc (-D) D : Set (PhaseTorus × ℝ)).Nonempty :=
    ⟨(0,0),mem_univ _,neg_nonpos.mpr hp.le,hp.le⟩
  obtain ⟨p,_,h⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMinOn hs cf.continuousOn
  refine ⟨D,min (f p) 1,hp,lt_min (pf p) one_pos,bound,fun V => ?_⟩
  refine ⟨hf.comp (continuous_const.prodMk continuous_id),fun y => ?_,fun z w => ?_⟩
  · by_cases hy : |y| ≤ D
    · exact (min_le_left _ _).trans (h (show (V,y) ∈ univ ×ˢ Icc (-D) D from
        ⟨mem_univ _,abs_le.mp hy⟩))
    · have H : Continuous (g (V,y)) := hg.comp (continuous_const.prodMk continuous_id)
      apply (min_le_right _ _).trans
      have hh : (1:ℝ) = ∫ _ : X, (1:ℝ) ∂μ := by simp
      refine hh.trans_le (integral_mono (integrable_const _) (integrate H) ?_)
      intro z
      have h₁ := abs_sub_abs_le_abs_sub y (F V z)
      rw [abs_sub_comm y] at h₁
      have h₂ : 1 ≤ |F V z - y| := by linarith [bd V z]
      change 1 ≤ (F V z-y)^2
      rw [← sq_abs]
      exact one_le_pow₀ h₂
  · exact (abs_sub _ _).trans (by linarith [bound V z,bound V w])

def slope (c : ℂ) (d : ℝ) (V : PhaseTorus) (z : Stream J) := τ * scalar c d V (code c z)

theorem slope_cont (hc' : ‖c‖ < 1) (hd : 1 < d) (hs : d*‖c‖ < 1) (J : Finset ℂ) :
    Continuous (Function.uncurry (slope c d (J:=J))) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn (code_cont hc' J).continuousOn
  exact continuous_const.mul (cont_scalar hd hs continuous_fst ((code_cont hc' J).comp
    continuous_snd) (M:=M) (fun p => hM p.2 (mem_univ _)))

theorem slope_spread (hc : 0 < ‖c‖) (hc' : ‖c‖ < 1) (hd : 1 < d) (hs : d*‖c‖ < 1) :
    ∃ (J : Finset ℂ) (D v : ℝ), 0 < D ∧ 0 < v ∧
      (∀ V (z : Stream J), |slope c d V z| ≤ D) ∧
      ∀ V, scale (2*D) v (law J) (slope c d V) := by
  obtain ⟨J,hJ⟩ := witnesses hc hc' hd hs
  refine ⟨J,compact_spread (law J) (slope c d) (slope_cont hc' hd hs J) ?_⟩
  intro V y
  by_cases hy : y = 0
  · obtain ⟨u,hu,h⟩ := hJ V
    obtain ⟨z,hz⟩ := code_single c u hu
    exact ⟨z,by rw [slope,hz,hy];exact mul_ne_zero tau_pos.ne' h⟩
  · exact ⟨0,by simp [slope,Ne.symm hy]⟩

end ComplexWeierstrass.Conjugate
