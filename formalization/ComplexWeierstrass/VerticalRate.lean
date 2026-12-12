import ComplexWeierstrass.Mixture

/-! Dimension of a mixture of expanded restricted height measures.
Applying the ball estimates to a countable exhaustion avoids any
assumption that a component is typical for the original phase law. -/
noncomputable section
namespace ComplexWeierstrass.Fibres
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer
open scoped ENNReal ProbabilityTheory Topology

theorem StripBound_ball {μ : Measure Plane} {s C : ℝ} (h : StripBound μ C s) :
    BallBound μ C s := by
  intro y δ hδ hδ'
  refine (measure_mono ?_).trans (h 1 0 (by norm_num) y.2 δ hδ hδ')
  intro u hu
  have H := mem_ball.mp hu
  rw [Prod.dist_eq] at H
  simpa only [strip,frame,mem_ofPred_eq,neg_zero,zero_mul,zero_add,one_mul,Real.dist_eq]
    using (max_lt_iff.mp H).2.le

private theorem restrictions {μ : Measure Plane} [IsFiniteMeasure μ] {ν : ℕ → Measure Plane}
    {s t : ℝ} (hst : s < t) (B : ℕ → ℝ) (pos : ∀ j, 0 < B j)
    (dom : ∀ j, ν j ≤ μ) (H : ∀ j, BallBound (ν j) (B j) t)
    (full : μ ≤ Measure.sum ν) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (ball x r)).toReal ≤ r^s := by
  apply ae_mono full
  apply Measure.ae_sum_iff.mpr
  intro j
  have : IsFiniteMeasure (ν j) := ⟨(dom j _).trans_lt (measure_lt_top _ _)⟩
  have hB := pos j
  filter_upwards [local_compare μ (ν j)] with x hx
  obtain ⟨C,hC,hc⟩ := hx
  filter_upwards [hc,Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),absorb hst (C*B j*2^t)] with r h hr h'
  have hr₀ := hr.1
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (H j x (2*r) (by positivity) (by linarith [hr.2]))
  rw [ENNReal.toReal_ofReal (by positivity),Real.mul_rpow (by norm_num) hr₀.le] at hh
  refine h.trans ((mul_le_mul_of_nonneg_left hh hC.le).trans (le_trans ?_ h'))
  exact le_of_eq (by ring)

/-- Every phase has planar lower exponent at least one, in the bilateral model. -/
theorem bilateral_lower {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) : SmallBalls (imageLaw b l V (Icc 0 1)) 1 := by
  intro s hs hs'
  obtain ⟨t,hst,ht⟩ := exists_between hs'
  obtain ⟨E,B,_,_,sub,full,pos,H⟩ := common_measures hb hl hl' (hs.trans_lt hst) ht
  let G (j : ℕ) := {u | (V,u) ∈ E j}
  let ν (j : ℕ) := imageLaw b l V (G j)
  have he (j : ℕ) : length.restrict (G j) = volume.restrict (G j) := by
    exact Measure.restrict_restrict_of_subset (show G j ⊆ Icc (0:ℝ) 1 from
      fun _ hu => (sub j hu).2)
  have mv := measurable_planar b l V
  change ∀ᵐ x ∂length.map (planar b l V), _
  refine restrictions (μ:=length.map (planar b l V)) (ν:=ν) hst B pos ?_ (fun j => StripBound_ball (H j V)) ?_
  · intro j
    unfold ν imageLaw
    rw [← he j]
    exact Measure.map_mono Measure.restrict_le_self mv
  · have H' : ∀ᵐ x ∂length, x ∈ ⋃ j, G j :=
      (full V).mono fun _ hx => mem_iUnion.mpr hx
    have le : length ≤ Measure.sum (fun j => length.restrict (G j)) :=
      (Measure.restrict_eq_self_of_ae_mem H').symm.le.trans Measure.restrict_iUnion_le
    simpa only [Measure.map_sum mv.aemeasurable,he,ν,imageLaw] using Measure.map_mono le mv

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Plane) [IsFiniteKernel κ] (γ : Kernel Y X) [IsMarkovKernel γ]

theorem mixture_lower {b l d : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    {V : X → PhaseTorus} {p : X → Plane} {r : X → ℝ}
    (mV : Measurable V) (mp : Measurable p) (mr : Measurable r) (hr : ∀ x, 1 ≤ r x)
    (y : Y) (good : ∀ᵐ x ∂γ y, κ x ≪ length.map (observedHeight b l V p r x) ∧
        SmallBalls (imageLaw b l (V x) (Icc 0 1)) d) : SmallBalls ((κ ∘ₖ γ) y) d := by
  intro s hs hs'
  obtain ⟨t,hst,ht⟩ := exists_between hs'
  obtain ⟨ν,B,pos,dom,_,bounds,full⟩ := frostman_mixtures κ γ hb hl hl'
    (hs.trans hst.le) (by norm_num : (0:ℝ) < 1/2) (by norm_num) mV mp mr hr
  refine restrictions (ν:=fun j => ν j y) hst B pos (fun j => dom j y)
    (fun j => (bounds j y).1) ?_
  apply Measure.le_intro
  intro A hA _
  rw [← full y d (good.mono fun _ hx => ⟨hx.1,Or.inr ⟨ht,hx.2⟩⟩) A hA]
  exact iSup_le (fun j => Measure.le_sum (fun j => ν j y) j A)

theorem rate_lower {μ : Measure Plane} [IsFiniteMeasure μ] {d : ℝ}
    (H : SmallBalls μ d) :
    ∀ᵐ x ∂μ, ∀ v, LocalRate μ x v → d ≤ v := by
  have all : ∀ᵐ x ∂μ, ∀ q : ℚ, (q:ℝ) < d →
      ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (ball x r)).toReal ≤ r^(q:ℝ) := by
    apply ae_all_iff.mpr
    intro q
    by_cases h : (q:ℝ) < d
    · exact (H.compare μ h).mono fun _ hx _ => hx
    · exact .of_forall fun _ h' => (h h').elim
  have sup : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  filter_upwards [all,sup] with x hx hx'
  intro v hv
  by_contra! h
  obtain ⟨q,hv',hd'⟩ := exists_rat_btwn h
  obtain ⟨r,hr,h0,hh⟩ := ((hx q hd').and
    (Filter.Eventually.and (p:=fun r : ℝ => r ∈ Ioo (0:ℝ) 1) (Ioo_mem_nhdsGT zero_lt_one)
    (hv.eventually (eventually_lt_nhds hv')))).exists
  have hp := ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hx' _ (ball_mem_nhds x h0.1)).ne'
    (measure_ne_top μ _)
  have hle := Real.log_le_log hp hr
  rw [Real.log_rpow h0.1] at hle
  exact (not_lt.mpr hle) ((div_lt_iff_of_neg (Real.log_neg h0.1 h0.2)).mp hh)

/-- The lower estimate v ≥ d for the conditional dimension from §5. -/
theorem vertical_dimension {b l d : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    {V : X → PhaseTorus} {p : X → Plane} {r : X → ℝ}
    (mV : Measurable V) (mp : Measurable p) (mr : Measurable r) (hr : ∀ x, 1 ≤ r x)
    (y : Y) (good : ∀ᵐ x ∂γ y, κ x ≪ length.map (observedHeight b l V p r x) ∧
        SmallBalls (imageLaw b l (V x) (Icc 0 1)) d) :
    ∀ᵐ z ∂(κ ∘ₖ γ) y, ∀ v, LocalRate ((κ ∘ₖ γ) y) z v → d ≤ v :=
  rate_lower (mixture_lower κ γ hb hl hl' mV mp mr hr y good)

end ComplexWeierstrass.Fibres
