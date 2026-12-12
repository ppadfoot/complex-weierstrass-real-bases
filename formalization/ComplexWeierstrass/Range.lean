import ComplexWeierstrass.Comparison

/-! From graph small balls to range small balls. We thicken the witness times
by a real interval and integrate in both orders. No alignment of times with
dyadic cells is needed. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

theorem thicken (μ : Measure ℝ) [IsFiniteMeasure μ] {G J : Set ℝ}
    {f : ℝ → ℂ} (hf : Continuous f) {r R M : ℝ} (_hr : 0 < r)
    (wide : ∀ x ∈ G, ∀ z ∈ ball x r, z ∈ J ∧ dist (f z) (f x) ≤ R-r)
    (good : ∀ x ∈ G, ((μ.map (track f)) (ball (track f x) (2*r))).toReal ≤ M)
    (y : ℂ) :
    ENNReal.ofReal (2*r) * (μ.restrict G).map f (ball y r) ≤
      ENNReal.ofReal M * (volume.restrict J).map f (ball y R) := by
  let A := f ⁻¹' ball y r
  let B := f ⁻¹' ball y R ∩ J
  have ma : MeasurableSet A := hf.measurable measurableSet_ball
  let Q : Set (ℝ × ℝ) := {p | p.1 ∈ A ∧ dist p.2 p.1 < r}
  have mq : MeasurableSet Q := (measurable_fst ma).inter
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  let m := μ.restrict G
  have H : ((m.prod volume) Q) = ENNReal.ofReal (2*r) * m.map f (ball y r) := by
    rw [Measure.prod_apply mq, Measure.map_apply hf.measurable measurableSet_ball]
    change _ = _ * m A
    rw [← setLIntegral_const,← lintegral_indicator ma]
    apply lintegral_congr
    intro x
    by_cases h : x ∈ A
    · have hq : Prod.mk x ⁻¹' Q = ball x r := by
        ext z
        simp only [mem_preimage, Q,mem_ofPred_eq, h, true_and,mem_ball]
      rw [hq,Real.volume_ball,indicator_of_mem h]
    · have hq : Prod.mk x ⁻¹' Q = ∅ := by
        ext z
        simp [Q,h]
      rw [hq,measure_empty,indicator_of_notMem h]
  rw [← H,Measure.prod_apply_symm mq,Measure.map_apply hf.measurable measurableSet_ball,
    Measure.restrict_apply (hf.measurable measurableSet_ball)]
  let F (z : ℝ) := m ((fun x => (x,z)) ⁻¹' Q)
  have mz : Measurable F := measurable_measure_prodMk_right mq
  have bound (z : ℝ) : F z ≤ B.indicator (fun _ => ENNReal.ofReal M) z := by
    let U := (fun x => (x,z)) ⁻¹' Q
    have hu : MeasurableSet U := measurable_prodMk_right mq
    change μ.restrict G U ≤ _
    rw [Measure.restrict_apply hu]
    by_cases h : (U ∩ G).Nonempty
    · obtain ⟨x,⟨hx,hz⟩,hg⟩ := h
      obtain ⟨hj,hf'⟩ := wide x hg z hz
      have hy : dist (f x) y < r := hx
      have hB : z ∈ B := ⟨mem_ball.mpr (by linarith [dist_triangle (f z) (f x) y]),hj⟩
      rw [indicator_of_mem hB]
      have ht : Continuous (track f) := continuous_id.prodMk hf
      have g := good x hg
      have gg := (ENNReal.ofReal_toReal (measure_ne_top (μ.map (track f))
        (ball (track f x) (2*r)))).symm.trans_le (ENNReal.ofReal_le_ofReal g)
      rw [Measure.map_apply ht.measurable measurableSet_ball] at gg
      apply le_trans _ gg
      apply measure_mono
      rintro x' ⟨⟨hx',hz'⟩,_⟩
      apply mem_ball.mpr
      rw [Prod.dist_eq]
      change max (dist x' x) (dist (f x') (f x)) < 2*r
      have hy' : dist (f x') y < r := hx'
      change dist z x < r at hz
      change dist z x' < r at hz'
      exact max_lt (by linarith [dist_triangle_left x' x z])
        (by linarith [dist_triangle_right (f x') (f x) y])
    · rw [not_nonempty_iff_eq_empty.mp h,measure_empty]
      exact bot_le
  have sub : {z | F z ≠ 0} ⊆ B := by
    intro z hz
    by_contra h
    have k := bound z
    rw [indicator_of_notMem h] at k
    exact hz (nonpos_iff_eq_zero.mp k)
  let S := {z | F z ≠ 0}
  have ms : MeasurableSet S := (measurableSet_eq_fun mz measurable_const).compl
  have le (z : ℝ) : F z ≤ S.indicator (fun _ => ENNReal.ofReal M) z := by
    by_cases h : z ∈ S
    · rw [indicator_of_mem h]
      simpa only [indicator_of_mem (sub h)] using bound z
    · rw [indicator_of_notMem h]
      exact (not_not.mp h).le
  apply (lintegral_mono le).trans
  rw [lintegral_indicator ms,setLIntegral_const]
  exact mul_le_mul_right (measure_mono sub) _



/-- One step of the range exponent improvement. The graph estimates
only have to hold on the restricted time set at the centre of each ball. -/
theorem range_gain (μ : Measure ℝ) [IsFiniteMeasure μ] {I J : Set ℝ}
    (hi : ∀ᵐ x ∂μ, x ∈ I) (hj : Bornology.IsBounded J)
    {f : ℝ → ℂ} (hf : Continuous f) {a C : ℝ} (ha : 0 < a) (hc : 0 < C)
    (wide : ∀ x ∈ I, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z ∈ ball x r,
      z ∈ J ∧ dist (f z) (f x) ≤ C*r^a-r)
    {s d : ℝ} (hs : 1 < s)
    (graph : SmallBalls (μ.map (track f)) s) (image : SmallBalls (μ.map f) d) :
    SmallBalls (μ.map f) (s-1+a*d) := by
  intro t _ ht
  let e := (s-1+a*d-t)/(2*(1+a))
  have he : 0 < e := by unfold e; exact div_pos (sub_pos.mpr ht) (by positivity)
  let u := max 1 (s-e)
  let v := d-e
  have hu : u < s := max_lt hs (sub_lt_self _ he)
  have hv : v < d := sub_lt_self _ he
  have gap : t < u-1+a*v := by
    have ee : 2*(1+a)*e = s-1+a*d-t := by unfold e;field_simp
    unfold v
    nlinarith [le_max_right 1 (s-e)]
  let Γ := μ.map (track f)
  let ν := μ.map f
  let σ := (volume.restrict J).map f
  let : IsFiniteMeasure (volume.restrict J) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hj.measure_lt_top⟩
  let G (n : ℕ) := {x ∈ I | ∀ r : ℝ, 0 < r → r < 1/(n+1:ℝ) →
    (Γ (ball (track f x) r)).toReal ≤ r^u}
  have full : ∀ᵐ x ∂μ, x ∈ ⋃ n, G n := by
    have ht' : Continuous (track f) := continuous_id.prodMk hf
    have pos : 0 ≤ u := zero_le_one.trans (le_max_left _ _)
    filter_upwards [hi,ae_of_ae_map ht'.measurable.aemeasurable (graph u pos hu)]
      with x hx h'
    obtain ⟨δ,hδ,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h'
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < δ from hδ)
    exact mem_iUnion.mpr ⟨n,hx,fun _ hr hr' => H ⟨hr,hr'.trans hn⟩⟩
  have dom : ν ≤ Measure.sum (fun n => (μ.restrict (G n)).map f) := by
    have le : μ ≤ Measure.sum (fun n => μ.restrict (G n)) :=
      (Measure.restrict_eq_self_of_ae_mem full).symm.le.trans Measure.restrict_iUnion_le
    simpa only [Measure.map_sum hf.measurable.aemeasurable] using Measure.map_mono le hf.measurable
  apply (ae_mono dom)
  apply Measure.ae_sum_iff.mpr
  intro n
  let τ := (μ.restrict (G n)).map f
  have ac : τ ≪ ν := Measure.absolutelyContinuous_of_le
    (Measure.map_mono Measure.restrict_le_self hf.measurable)
  filter_upwards [local_compare ν τ,ac.ae_le (image.compare σ hv)] with y h hσ
  obtain ⟨L,hL,hν⟩ := h
  let K := L*4^u*(C*2^a)^v
  have lim : Tendsto (fun r : ℝ => C*(2*r)^a) (𝓝[>] 0) (𝓝[>] 0) :=
    (scaled_zero hc ha).comp (scale_zero (by norm_num : (0:ℝ)<2))
  filter_upwards [hν,lim.eventually hσ,absorb gap K,
    (scale_zero (by norm_num : (0:ℝ)<2)).eventually (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)),
    (scale_zero (by norm_num : (0:ℝ)<4)).eventually
      (Ioo_mem_nhdsGT (by positivity : 0 < 1/(n+1:ℝ))),self_mem_nhdsWithin]
    with r hr hσ' hK h2 h4 hp
  have hr0 : 0 < r := hp
  have h2' : 0 < 2*r := h2.1
  have h4' : 2*(2*r) < 1/(n+1:ℝ) := by linarith [h4.2]
  have est := thicken μ (G := G n) (J := J) (M := (2*(2*r))^u) hf h2'
    (fun x hx => wide x hx.1 _ h2' h2.2.le)
    (fun x hx => hx.2 _ (by positivity) h4') y
  have fin : ENNReal.ofReal ((2*(2*r))^u) * σ (ball y (C*(2*r)^a)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have est' := ENNReal.toReal_mono fin est
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at est'
  have step : r * (τ (ball y (2*r))).toReal ≤ (2*(2*r))^u * (C*(2*r)^a)^v := by
    apply le_trans _ (est'.trans (mul_le_mul_of_nonneg_left hσ' (by positivity)))
    exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  apply hr.trans
  apply le_trans _ hK
  apply le_of_mul_le_mul_left _ hr0
  rw [mul_left_comm r L]
  apply (mul_le_mul_of_nonneg_left step hL.le).trans_eq
  have eq : r * r^(u-1+a*v) = r^u * (r^a)^v := by
    rw [← Real.rpow_mul hr0.le,← Real.rpow_add hr0,
      show u+a*v=(1:ℝ)+(u-1+a*v) by ring,Real.rpow_add hr0 1,Real.rpow_one]
  rw [mul_left_comm r K,eq,show 2*(2*r)=4*r by ring, Real.mul_rpow (by norm_num) hr0.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr0.le,
      ← mul_assoc C,Real.mul_rpow (by positivity : 0 ≤ C*2^a) (by positivity)]
  unfold K
  ring




/-- The range inequality for any exponent below the fixed point, on a
bounded time set. Null-measurability of the time set is not needed. -/
theorem curve_range {b a s : ℝ} (hb : 1 < b) (ha : 0 < a) (ha1 : a < 1)
    (θ : ℕ → ℝ) {g : ℝ → ℂ} (hg : LocallyLipschitz g) {E : Set ℝ}
    (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) (hs : 1 < s)
    (graph : SmallBalls (observed (track (curve b a θ + g)) E) s) :
    SmallBalls (observed (curve b a θ + g) E) ((s-1)/(1-a)) := by
  let f := curve b a θ + g
  have hf : Continuous f := (continuous_curve hb ha θ).add hg.continuous
  have ht : Continuous (track f) := continuous_id.prodMk hf
  let μ := volume.restrict E
  let : IsFiniteMeasure μ := ⟨by
    unfold μ;rw [Measure.restrict_apply_univ]; exact hE.measure_lt_top⟩
  have raw : SmallBalls (μ.map (track f)) s := (raw_iff ht hE hp _).mp graph
  obtain ⟨R,hR⟩ := hE.exists_norm_le
  let I := Icc (-R) R
  let J := Icc (-(R+1)) (R+1)
  have he : E ⊆ I := by
    intro x hx
    apply abs_le.mp
    simpa [Real.norm_eq_abs] using hR x hx
  have hi : ∀ᵐ x ∂μ, x ∈ I := by
    exact (ae_mono (Measure.restrict_mono_set volume he)) (ae_restrict_mem measurableSet_Icc)
  have hj : Bornology.IsBounded J := isBounded_Icc _ _
  obtain ⟨L,hL,H⟩ := curve_holder hb ha ha1 le_rfl
  obtain ⟨K,hK⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact J from isCompact_Icc)
  let C := (L+K)+1
  have hc : 0 < C := by unfold C; positivity
  have wide : ∀ x ∈ I, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z ∈ ball x r,
      z ∈ J ∧ dist (f z) (f x) ≤ C*r^a-r := by
    intro x hx r hr hr' z hz
    have hz' : |z-x| < r := by simpa [Real.dist_eq] using (mem_ball.mp hz)
    have hzx := abs_lt.mp hz'
    have mx : x ∈ J := by
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have mz : z ∈ J := by
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    refine ⟨mz,?_⟩
    unfold f
    rw [dist_eq_norm,Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    apply (norm_add_le _ _).trans
    have hy := (H θ z x (hz'.le.trans hr')).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hz'.le ha.le) hL.le)
    have hG := hK.dist_le_mul z mz x mx
    rw [Real.dist_eq, dist_eq_norm] at hG
    have ra := Real.self_le_rpow_of_le_one hr.le hr' ha1.le
    have hg' := hG.trans (mul_le_mul_of_nonneg_left (hz'.le.trans ra) K.2)
    unfold C
    linarith
  let D := (s-1)/(1-a)
  have eq : D*(1-a)=s-1 := div_mul_cancel₀ _ (sub_pos.mpr ha1).ne'
  have step (n : ℕ) : SmallBalls (μ.map f) (D * (1-a^n)) := by
    induction n with
    | zero =>
      simp only [pow_zero,sub_self,mul_zero]
      exact fun _ h h' => (not_lt_of_ge h h').elim
    | succ n ih =>
      rw [show D*(1-a^(n+1))=s-1+a*(D*(1-a^n)) by rw [pow_succ];linear_combination eq]
      exact range_gain μ hi hj hf ha hc wide hs raw ih
  apply (raw_iff hf hE hp _).mpr
  have lim : Tendsto (fun n : ℕ => D*(1-a^n)) atTop (𝓝 D) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1).const_sub 1).const_mul D
  intro t ht' htd
  obtain ⟨n,hn⟩ := (lim.eventually (lt_mem_nhds htd)).exists
  exact step n t ht' hn

theorem rough_of_graph {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha1 : a < 1)
    (θ : ℕ → ℝ) {g : ℝ → ℂ} (hg : LocallyLipschitz g) {E : Set ℝ}
    (hE : Bornology.IsBounded E) (hp : volume E ≠ 0)
    (space : SmallBalls (observed (track (curve b a θ + g)) E) (min (3-2*a) (1/a))) :
    Dimensions (curve b a θ + g) E (min 2 (1/a)) ∧
    Dimensions (track (curve b a θ + g)) E (min (3-2*a) (1/a)) := by
  have hs : 1 < min (3-2*a) (1/a) :=
    lt_min (by linarith) ((lt_div_iff₀ ha).mpr (by linarith))
  have image := curve_range hb ha ha1 θ hg hE hp hs space
  have eq : (min (3-2*a) (1/a)-1)/(1-a) = min 2 (1/a) := by
    rw [← min_sub_sub_right, ← min_div_div_right (sub_nonneg.mpr ha1.le)]
    congr 1
    · exact (div_eq_iff (by linarith : 1-a ≠ 0)).mpr (by ring)
    · exact (div_eq_iff (by linarith : 1-a ≠ 0)).mpr (by field_simp)
  rw [eq] at image
  exact rough_of_mass hb ha ha1 θ hg hE hp image space

end ComplexWeierstrass
