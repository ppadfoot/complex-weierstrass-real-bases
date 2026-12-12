import ComplexWeierstrass.Critical
import Mathlib.Probability.Kernel.CondDistrib

/-! A density criterion for slices. We differentiate the conditional
probabilities on a countable base and use only a lower limit of slab masses. -/
noncomputable section
namespace ComplexWeierstrass.Slicing
open MeasureTheory ProbabilityTheory Filter Set Metric TopologicalSpace
open scoped ENNReal Topology ProbabilityTheory

abbrev Space := ℝ × ℂ

def rad (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity
theorem rad_zero : Tendsto rad atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num),Eventually.of_forall rad_pos⟩

def slabRatio (μ : Measure Space) (L : Space → ℝ) (a : ℝ) (U : Set Space) (n : ℕ) :=
  μ (L ⁻¹' closedBall a (rad n) ∩ U) / ENNReal.ofReal (2*rad n)

def lowerRatio (μ : Measure Space) (L : Space → ℝ) (z : Space) (k : ℕ) :=
  liminf (slabRatio μ L (L z) (ball z (4*rad k))) atTop

def RegularLevel (ν : Measure ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, (ν (closedBall a r)).toReal ≤ C*r

def Thin (μ : Measure Space) (L : Space → ℝ) (d : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t < d → ∀ᵐ z ∂μ, ∀ᶠ k in atTop,
    lowerRatio μ L z k ≤ ENNReal.ofReal ((rad k)^t)

variable (μ : Measure Space) [IsFiniteMeasure μ] {L : Space → ℝ}

private theorem diff (hL : Measurable L) {U : Set Space} (hU : MeasurableSet U) :
    ∀ᵐ a ∂μ.map L, Tendsto (fun n => μ (L ⁻¹' closedBall a (rad n) ∩ U) /
        μ.map L (closedBall a (rad n))) atTop (𝓝 (condDistrib id L μ a U)) := by
  let ν := μ.map L
  let F (a : ℝ) := condDistrib id L μ a U
  have hm : Measurable F := Kernel.measurable_coe _ hU
  have eq (s : Set ℝ) (hs : MeasurableSet s) :
      ∫⁻ a in s, F a ∂ν = μ (L ⁻¹' s ∩ U) := by
    unfold ν
    rw [Measure.restrict_map hL hs, lintegral_map hm hL]
    exact setLIntegral_preimage_condDistrib hL aemeasurable_id hU hs
  have hf : (∫⁻ a, F a ∂ν) ≠ ∞ := by
    rw [← setLIntegral_univ,eq univ MeasurableSet.univ]
    exact measure_ne_top _ _
  filter_upwards [(Besicovitch.vitaliFamily ν).ae_tendsto_lintegral_div hm.aemeasurable hf]
    with a ha
  have H := ha.comp ((Besicovitch.tendsto_filterAt ν a).comp rad_zero)
  simp only [Function.comp_def,eq _ measurableSet_closedBall] at H
  exact H

private theorem product_bound {u v w : ℕ → ℝ≥0∞} {A B C : ℝ≥0∞}
    (hu : Tendsto u atTop (𝓝 A)) (ha : A ≠ ∞) (hw : Tendsto w atTop (𝓝 B))
    (h : ∀ n, w n ≤ u n * v n) (hv : liminf v atTop ≤ C) (hc : C ≠ ∞) :
    B ≤ A*C := by
  have hv' : liminf v atTop ≠ ∞ := (hv.trans_lt (lt_top_iff_ne_top.mpr hc)).ne
  have H : liminf w atTop ≤ liminf (u*v) atTop :=
    liminf_le_liminf (Eventually.of_forall h)
  rw [hw.liminf_eq] at H
  refine H.trans ((ENNReal.liminf_mul_le (Or.inr hv') (Or.inl ?_)).trans ?_)
  · rwa [hu.limsup_eq]
  · rw [hu.limsup_eq]
    exact mul_le_mul_right hv _

private theorem at_level (hL : Measurable L) :
    ∀ᵐ a ∂μ.map L, ∀ z : Space, L z = a → ∀ k : ℕ, ∀ R : ℝ≥0∞, R ≠ ∞ →
      lowerRatio μ L z k ≤ R →
      condDistrib id L μ a (ball z (rad k)) ≤ volume.rnDeriv (μ.map L) a * R := by
  let U (k i : ℕ) := ball (denseSeq Space i) (2*rad k)
  have D := ae_all_iff.mpr (fun k : ℕ => ae_all_iff.mpr fun i : ℕ =>
    diff μ hL (show MeasurableSet (U k i) from measurableSet_ball))
  filter_upwards [D,Besicovitch.ae_tendsto_rnDeriv volume (μ.map L),
    Measure.rnDeriv_lt_top volume (μ.map L)] with a ha ht hf
  intro z hz k R hR h
  obtain ⟨i,hi⟩ := (denseRange_denseSeq Space).exists_dist_lt z (rad_pos k)
  have sub : ball z (rad k) ⊆ U k i := by
    intro w hw
    exact mem_ball.mpr (by linarith [mem_ball.mp hw,dist_triangle w z (denseSeq Space i)])
  refine (measure_mono sub).trans ?_
  unfold lowerRatio at h
  rw [hz] at h
  refine product_bound (ht.comp rad_zero) hf.ne (ha k i) (fun n => ?_) h hR
  simp only [Function.comp_apply,Real.volume_closedBall,slabRatio]
  have hp := rad_pos n
  have e : ENNReal.ofReal (2*rad n) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [ENNReal.div_eq_inv_mul (a := ENNReal.ofReal _),mul_assoc,
    ENNReal.mul_div_cancel e ENNReal.ofReal_ne_top,← ENNReal.div_eq_inv_mul]
  refine ENNReal.div_le_div_right (measure_mono (inter_subset_inter_right _ ?_)) _
  intro w hw
  change dist w (denseSeq Space i) < 2*rad k at hw
  exact mem_ball.mpr (by linarith [rad_pos k,dist_triangle_right w z (denseSeq Space i)])

private theorem regular {ν : Measure ℝ} [IsFiniteMeasure ν] :
    ∀ᵐ a ∂ν, volume.rnDeriv ν a ≠ 0 → RegularLevel ν a := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv volume ν] with a H
  intro ha
  obtain ⟨C,_,hC,hc⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr ha)
  have hc0 := ENNReal.ofReal_pos.mp hC
  refine ⟨2/C,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, H.eventually (lt_mem_nhds hc)] with r hr h
  have hr0 : 0 < r := hr
  have b := (ENNReal.le_div_iff_mul_le (Or.inr (by rw [Real.volume_closedBall]; positivity))
    (Or.inl (measure_ne_top _ _))).mp (le_of_lt h)
  rw [Real.volume_closedBall] at b
  have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc0.le,ENNReal.toReal_ofReal (by positivity)] at e
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc0).mpr (by linarith)

private theorem law_on_fibre (hL : Measurable L) (S : Set Space) (hS : ∀ᵐ z ∂μ, z ∈ S) :
    ∀ᵐ a ∂μ.map L, ∀ᵐ z ∂condDistrib id L μ a, z ∈ S ∧ L z = a := by
  have h : ∀ᵐ w ∂(μ.map L) ⊗ₘ condDistrib id L μ, w.2 ∈ S ∧ L w.2 = w.1 := by
    rw [compProd_map_condDistrib aemeasurable_id]
    have h₁ : ∀ᵐ w ∂μ.map (fun x => (L x,id x)), w.2 ∈ S := by
      have hh : ∀ᵐ z ∂(μ.map (fun x => (L x,id x))).map Prod.snd, z ∈ S := by
        rw [Measure.map_map measurable_snd (hL.prodMk measurable_id)]
        simpa [Function.comp_def] using hS
      exact ae_of_ae_map measurable_snd.aemeasurable hh
    have h₂ : ∀ᵐ w ∂μ.map (fun x => (L x,id x)), L w.2 = w.1 := by
      apply (ae_map_iff (hL.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun (hL.comp measurable_snd) measurable_fst)).mpr
      exact Eventually.of_forall fun _ => rfl
    exact h₁.and h₂
  exact Measure.ae_ae_of_ae_compProd h

private theorem pass (hL : Measurable L) {P : Space → Prop} (hp : ∀ᵐ z ∂μ, P z) :
    ∀ᵐ a ∂μ.map L, ∀ᵐ z ∂condDistrib id L μ a, P z := by
  apply Measure.ae_ae_of_ae_comp
  rw [condDistrib_comp_map hL.aemeasurable aemeasurable_id,Measure.map_id]
  exact hp


private theorem at_all_scales {ν : Measure Space} [IsFiniteMeasure ν] {z : Space}
    {C : ℝ≥0∞} (hc : C ≠ ∞) {s t : ℝ} (hs : 0 ≤ s) (ht : s < t)
    (bound : ∀ᶠ k in atTop, ν (ball z (rad k)) ≤ C * ENNReal.ofReal ((rad k)^t)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (ν (ball z r)).toReal ≤ r^s := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp bound
  filter_upwards [Ioo_mem_nhdsGT (rad_pos N), absorb ht (C.toReal * 2^t)] with r hr h
  have hr1 : r ≤ 1 := hr.2.le.trans (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  obtain ⟨k,h1,h2⟩ := exists_nat_pow_near_of_lt_one hr.1 hr1
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hk : N ≤ k := by
    by_contra! hlt
    exact (not_lt.mpr (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) hlt)) (h1.trans hr.2)
  have h3 := (measure_mono (ball_subset_ball h2)).trans (hN k hk)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) h3).trans
    (le_trans ?_ h)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (rad_pos _).le _),
    mul_assoc,← Real.mul_rpow (by norm_num) hr.1.le]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (rad_pos _).le ?_ (hs.trans ht.le))
    ENNReal.toReal_nonneg
  rw [pow_succ] at h1
  unfold rad
  linarith

/-- Almost every projected level has finite upper density, and the conditional
law on it has the claimed lower local exponent. No absolute continuity of
the original measure is assumed. -/
theorem conditional_slices (hL : Measurable L) {d : ℝ} (hd : 0 < d)
    (thin : Thin μ L d) (S : Set Space) (hS : ∀ᵐ z ∂μ, z ∈ S) :
    ∀ᵐ a ∂μ.map L, RegularLevel (μ.map L) a ∧ SmallBalls (condDistrib id L μ a) d ∧
      ∀ᵐ z ∂condDistrib id L μ a, z ∈ S ∧ L z = a := by
  let T := {t : ℚ // 0 ≤ (t:ℝ) ∧ (t:ℝ) < d}
  have H := ae_all_iff.mpr (fun t : T => pass μ hL (thin _ t.2.1 t.2.2))
  filter_upwards [H,at_level μ hL,law_on_fibre μ hL S hS,regular,
    Measure.rnDeriv_lt_top volume (μ.map L)] with a ha hK hsup hr hf
  let K := condDistrib id L μ a
  let C := volume.rnDeriv (μ.map L) a
  have ballBound (t : T) : ∀ᵐ z ∂K, ∀ᶠ k in atTop,
      K (ball z (rad k)) ≤ C * ENNReal.ofReal ((rad k)^(t.val:ℝ)) := by
    filter_upwards [ha t,hsup] with z hz hs
    filter_upwards [hz] with k hk
    exact hK z hs.2 k _ ENNReal.ofReal_ne_top hk
  refine ⟨hr ?_,?_,hsup⟩
  · intro h0
    have supp : ∀ᵐ z ∂K, z ∈ K.support := Measure.support_mem_ae
    obtain ⟨z,hz,hb⟩ := (supp.and (ballBound ⟨0,by simp [hd]⟩)).exists
    obtain ⟨k,hk⟩ := hb.exists
    have hp := (Measure.mem_support_iff_forall _).mp hz _ (ball_mem_nhds z (rad_pos k))
    change C = 0 at h0
    rw [h0,zero_mul] at hk
    exact hp.not_ge hk
  · intro s hs hs'
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hs'
    filter_upwards [ballBound ⟨t,hs.trans ht.le,ht'⟩] with z hz
    exact at_all_scales hf.ne hs ht hz

end ComplexWeierstrass.Slicing
