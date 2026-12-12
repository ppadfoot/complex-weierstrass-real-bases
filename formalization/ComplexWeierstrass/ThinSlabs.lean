import ComplexWeierstrass.Directions

/-! Dimension loss at most one for almost every projection in the family.
An induction on annuli avoids any finite-energy hypothesis. -/
noncomputable section
namespace ComplexWeierstrass.Slicing
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

variable (μ : Measure Space) [IsFiniteMeasure μ]

private def event (z : Space) (r t : ℝ) : Set (Param × Space) :=
  {p | dist (project p.1 p.2) (project p.1 z) ≤ t ∧ dist p.2 z < r}

private theorem event_meas (z : Space) (r t : ℝ) : MeasurableSet (event z r t) := by
  apply MeasurableSet.inter
  · exact measurableSet_le (show Measurable (fun p : Param × Space => dist (project p.1 p.2)
      (project p.1 z)) by unfold project;fun_prop) measurable_const
  · exact measurableSet_lt (measurable_snd.dist measurable_const) measurable_const

private theorem outer_ring (z : Space) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (directions.prod μ) (event z r t) ≤ (directions.prod μ) (event z (r/2) t) +
      ENNReal.ofReal (48*t/r) * μ (ball z r) := by
  let A := event z r t \ event z (r/2) t
  have ha : MeasurableSet A := (event_meas _ _ _).diff (event_meas _ _ _)
  have sub : event z r t ⊆ event z (r/2) t ∪ A := by
    intro x hx
    by_cases h : x ∈ event z (r/2) t
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  rw [Measure.prod_apply_symm ha,← setLIntegral_const,← lintegral_indicator measurableSet_ball]
  apply lintegral_mono
  intro w
  by_cases hw : w ∈ ball z r
  · rw [indicator_of_mem hw]
    by_cases h : r/2 ≤ dist w z
    · have H := transverse (by positivity : 0 < r/2) ht h
      rw [show 24*t/(r/2) = 48*t/r by ring] at H
      exact (measure_mono (fun _ hx => hx.1.1)).trans H
    · have e : (fun p => (p,w)) ⁻¹' A = ∅ := by
        apply eq_empty_of_forall_notMem
        exact fun _ hx => hx.2 ⟨hx.1.1,lt_of_not_ge h⟩
      simp only [e,measure_empty,zero_le]
  · have e : (fun p => (p,w)) ⁻¹' A = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ hx => hw hx.1.2
    simp only [e,measure_empty,zero_le]

private theorem mean_event {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Space) (t r : ℝ), 0 < t → 0 < r →
      (∀ R ∈ Ioc 0 r, μ (ball z R) ≤ ENNReal.ofReal (R^(1+u))) →
      (directions.prod μ) (event z r t) ≤ ENNReal.ofReal (C*t*r^u) := by
  let q := (1/2:ℝ)^u
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hu
  have hq0 : 0 < q := by unfold q;positivity
  let C := 48/(1-q)
  have hC : 1 ≤ C := (le_div_iff₀ (sub_pos.mpr hq)).mpr (by linarith)
  have hc := zero_lt_one.trans_le hC
  refine ⟨C,hc,fun z t r ht hr H => ?_⟩
  have small (R : ℝ) (hR : 0 < R) (h : R ≤ t)
      (hm : μ (ball z R) ≤ ENNReal.ofReal (R^(1+u))) :
      (directions.prod μ) (event z R t) ≤ ENNReal.ofReal (C*t*R^u) := by
    have sub : event z R t ⊆ univ ×ˢ ball z R := fun _ hx => ⟨mem_univ _,hx.2⟩
    refine (measure_mono sub).trans ?_
    rw [Measure.prod_prod,measure_univ,one_mul]
    refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_add hR,Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (h.trans (le_mul_of_one_le_left ht.le hC)) (by positivity)
  obtain ⟨n,hn⟩ := ((rad_zero.mono_right nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (div_pos ht hr))).exists
  have cap : r*rad n ≤ t := by
    have h : rad n < t/r := hn
    rw [mul_comm];exact ((lt_div_iff₀ hr).mp h).le
  clear hn
  induction n generalizing r with
  | zero =>
    simp [rad] at cap
    exact small r hr cap (H r ⟨hr,le_rfl⟩)
  | succ n ih =>
    have inner : r/2 * rad n ≤ t := by
      unfold rad at *
      rw [pow_succ] at cap
      linarith
    have m := ih (r/2) (by positivity)
      (fun R h => H R ⟨h.1,h.2.trans (by linarith)⟩) inner
    refine (outer_ring μ z hr ht).trans ((add_le_add m
      (mul_le_mul_right (H r ⟨hr,le_rfl⟩) (ENNReal.ofReal (48*t/r)))).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply le_of_eq
    congr 1
    have eq : C*(1-q) = 48 := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
    rw [show r/2 = r*(1/2) by ring,Real.mul_rpow hr.le (by norm_num),
      Real.rpow_add hr,Real.rpow_one]
    change C*t*(r^u*q) + 48*t/r*(r*r^u) = C*t*r^u
    field_simp
    linear_combination -eq

private def test (k n : ℕ) (x : Param × Space) :=
  slabRatio μ (project x.1) (project x.1 x.2) (ball x.2 (4*rad k)) n

private theorem measurable_test (k n : ℕ) : Measurable (test μ k n) := by
  let A : Set ((Param × Space) × Space) :=
    {x | dist (project x.1.1 x.2) (project x.1.1 x.1.2) ≤ rad n ∧
      dist x.2 x.1.2 < 4*rad k}
  have ma : MeasurableSet A := by
    exact (measurableSet_le (show Measurable (fun x : (Param × Space) × Space =>
      dist (project x.1.1 x.2) (project x.1.1 x.1.2)) by unfold project;fun_prop)
      measurable_const).inter (measurableSet_lt
        (measurable_snd.dist (measurable_snd.comp measurable_fst)) measurable_const)
  exact (measurable_measure_prodMk_left (ν := μ) ma).div measurable_const

private theorem measurable_lower (k : ℕ) :
    Measurable (fun x : Param × Space => lowerRatio μ (project x.1) x.2 k) :=
  Measurable.liminf (measurable_test μ k)

private theorem local_mean {u : ℝ} (hu : 0 < u) (z : Space)
    (H : ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (ball z r)).toReal ≤ r^(1+u)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop,
      (∫⁻ p, lowerRatio μ (project p) z k ∂directions) ≤ ENNReal.ofReal (B*(rad k)^u) := by
  obtain ⟨C,hC,h⟩ := mean_event μ hu
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhdsWithin_iff.mp H
  refine ⟨C*4^u/2,by positivity,?_⟩
  filter_upwards [(rad_zero.mono_right nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (by positivity : 0 < ε/4))] with k hk
  have hk' : rad k < ε/4 := hk
  have hk0 := rad_pos k
  have good : ∀ R ∈ Ioc 0 (4*rad k), μ (ball z R) ≤ ENNReal.ofReal (R^(1+u)) := by
    intro R hR
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    refine ENNReal.ofReal_le_ofReal (hb ⟨?_,hR.1⟩)
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hR.1]
    linarith [hR.2]
  have hm (n : ℕ) : Measurable (fun p => test μ k n (p,z)) :=
    (measurable_test μ k n).comp (measurable_id.prodMk measurable_const)
  refine (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le'
    (Eventually.frequently (Eventually.of_forall fun n => ?_)))
  have ht := rad_pos n
  let c := ENNReal.ofReal (2*rad n)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let A := event z (4*rad k) (rad n)
  have ma : MeasurableSet A := event_meas _ _ _
  change (∫⁻ p, μ (Prod.mk p ⁻¹' A) / c ∂directions) ≤ _
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left ma),← Measure.prod_apply ma,
    ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff hc ENNReal.ofReal_ne_top]
  refine (h z _ _ ht (by positivity) good).trans_eq ?_
  unfold c
  rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num) hk0.le]
  congr 1
  ring


private theorem thin_at {t u : ℝ} (ht : 0 ≤ t) (htu : t < u) (z : Space)
    (hz : ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (ball z r)).toReal ≤ r^(1+u)) :
    ∀ᵐ p ∂directions, ∀ᶠ k in atTop,
      lowerRatio μ (project p) z k ≤ ENNReal.ofReal ((rad k)^t) := by
  obtain ⟨B,hB,h⟩ := local_mean μ (ht.trans_lt htu) z hz
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let q := (1/2:ℝ)^(u-t)
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr htu)
  have hq0 : 0 < q := by unfold q;positivity
  let A (k : ℕ) := {p : Param | N ≤ k ∧ ENNReal.ofReal ((rad k)^t) ≤ lowerRatio μ (project p) z k}
  have maj (k : ℕ) : directions (A k) ≤ ENNReal.ofReal B * ENNReal.ofReal q ^ k := by
    by_cases h : N ≤ k
    · have hm : Measurable (fun p => lowerRatio μ (project p) z k) :=
        by
          have hh := (measurable_lower μ k).comp (show Measurable (fun p : Param => (p,z)) from
            measurable_id.prodMk measurable_const)
          simpa only [Function.comp_def] using hh
      have hp := rad_pos k
      have hp' : ENNReal.ofReal (rad k ^ t) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      refine (measure_mono (show A k ⊆ {p | ENNReal.ofReal ((rad k)^t) ≤ lowerRatio μ (project p) z k}
        from fun _ hx => hx.2)).trans
        ((meas_ge_le_lintegral_div (μ := directions) hm.aemeasurable hp' ENNReal.ofReal_ne_top).trans
          ((ENNReal.div_le_div_right (hN k h) _).trans_eq ?_))
      rw [← ENNReal.ofReal_pow hq0.le,← ENNReal.ofReal_mul hB.le,
        ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      unfold q
      rw [Real.rpow_pow_comm (by norm_num)]
      change B*(rad k)^u/(rad k)^t = B*(rad k)^(u-t)
      rw [Real.rpow_sub hp,mul_div_assoc]
    · simp [A,h]
  have finite : (∑' k, directions (A k)) ≠ ∞ := by
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum maj).trans_lt ?_
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by simpa using
        (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hq)).ne'))
  filter_upwards [ae_eventually_notMem finite] with p hp
  filter_upwards [hp,eventually_ge_atTop N] with k hk hkn
  exact le_of_not_ge (fun h => hk ⟨hkn,h⟩)

private theorem thin_product {d t : ℝ} (ht : 0 ≤ t) (htd : t < d)
    (H : SmallBalls μ (1+d)) :
    ∀ᵐ p ∂directions, ∀ᵐ z ∂μ, ∀ᶠ k in atTop,
      lowerRatio μ (project p) z k ≤ ENNReal.ofReal ((rad k)^t) := by
  let P (x : Param × Space) (k : ℕ) :=
    lowerRatio μ (project x.1) x.2 k ≤ ENNReal.ofReal ((rad k)^t)
  have hm : MeasurableSet {x : Param × Space | ∀ᶠ k in atTop, P x k} := by
    simp only [eventually_atTop]
    simp only [ofPred_exists,ofPred_forall]
    exact MeasurableSet.iUnion (fun n => MeasurableSet.iInter (fun k =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_lower μ k) measurable_const))
  obtain ⟨u,hu,hu'⟩ := exists_between htd
  have ha : ∀ᵐ x ∂directions.prod μ, ∀ᶠ k in atTop, P x k := by
    rw [← Measure.prod_swap]
    apply (ae_map_iff measurable_swap.aemeasurable hm).mpr
    apply (Measure.ae_prod_iff_ae_ae (measurable_swap hm)).mpr
    filter_upwards [H (1+u) (by linarith) (by linarith)] with z hz
    exact thin_at μ ht hu z hz
  exact Measure.ae_ae_of_ae_prod ha

theorem thin_directions {d : ℝ} (H : SmallBalls μ (1+d)) :
    ∀ᵐ p ∂directions, Thin μ (project p) d := by
  let T := {t : ℚ // 0 ≤ (t:ℝ) ∧ (t:ℝ) < d}
  filter_upwards [ae_all_iff.mpr (fun t : T => thin_product μ t.2.1 t.2.2 H)] with p hp
  intro t ht ht'
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht'
  filter_upwards [hp ⟨q,ht.trans hq.le,hq'⟩] with z hz
  filter_upwards [hz] with k hk
  exact hk.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge
    (rad_pos k) (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) hq.le))

/-- A slice whose conditional law has the full lower exponent, with a
simultaneous density bound for the projected measure at the same level. -/
theorem select_slice [IsProbabilityMeasure μ] {d : ℝ} (hd : 0 < d)
    (H : SmallBalls μ (1+d)) (S : Set Space) (hS : ∀ᵐ z ∂μ, z ∈ S) :
    ∃ (p : Param) (a : ℝ) (ν : Measure Space), p.1 ∈ Icc (1:ℝ) 2 ∧ p.2 ∈ Icc (1:ℝ) 2 ∧
      RegularLevel (μ.map (project p)) a ∧ IsProbabilityMeasure ν ∧
      SmallBalls ν d ∧ ∀ᵐ z ∂ν, z ∈ S ∧ project p z = a := by
  obtain ⟨p,hp,ht⟩ := (params_mem.and (thin_directions μ H)).exists
  have : IsProbabilityMeasure (μ.map (project p)) :=
    Measure.isProbabilityMeasure_map (project_cont _).measurable.aemeasurable
  obtain ⟨a,ha,hk,hs⟩ := (conditional_slices μ (project_cont p).measurable hd ht S hS).exists
  exact ⟨p,a,_,hp.1,hp.2,ha,inferInstance,hk,hs⟩

end ComplexWeierstrass.Slicing
