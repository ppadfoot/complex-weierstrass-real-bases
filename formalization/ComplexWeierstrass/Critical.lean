import ComplexWeierstrass.Slope
import ComplexWeierstrass.Isolation

/-! Hausdorff, box and measure dimensions at the critical exponent. -/
noncomputable section
namespace ComplexWeierstrass
open Weierstrass Weierstrass.CriticalRay MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology
namespace Critical

private theorem budget {q u : ℝ} (hq : 0 < q) (hq1 : q < 1) (hu : u < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ J : ℕ, (m:ℝ≥0∞)^⌊δ*J⌋₊ * ENNReal.ofReal (q^J) ≤
      ENNReal.ofReal ((q^J)^u) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm'
  have hc : Continuous (fun t : ℝ => (m:ℝ)^t * q) :=
    (Real.continuous_const_rpow hm0.ne').mul continuous_const
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, (m:ℝ)^t * q < q^u := by
    refine (hc.continuousWithinAt (x := 0)).eventually (gt_mem_nhds ?_)
    simpa using Real.rpow_lt_rpow_of_exponent_gt hq hq1 hu
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ,p,hδ⟩ := (hpos.and he).exists
  have hδ0 : 0 < δ := p
  refine ⟨δ,hδ0,fun J => ?_⟩
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (m:ℝ)^(δ*J) * q^J := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hm' (Nat.floor_le (by positivity))
    _ = ((m:ℝ)^δ * q)^J := by rw [Real.rpow_mul_natCast hm0.le,mul_pow]
    _ ≤ (q^u)^J := by gcongr
    _ = _ := Real.rpow_pow_comm hq.le u J

private theorem interpolate (μ : Measure ℂ) {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hu : 0 ≤ u) (N : ℕ)
    (bound : ∀ n ≥ N, ∀ z, μ (ball z (q^n)) ≤ ENNReal.ofReal ((q^n)^u)) (z : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (ball z r)).toReal ≤ q⁻¹^u * r^u := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (by positivity : 0 < q^N))] with r hr h
  have hr0 : 0 < r := hr
  have hrN : r < q^N := h
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near_of_lt_one hr0
    (hrN.le.trans (pow_le_one₀ hq.le hq1.le)) hq hq1
  have hN : N ≤ n := by
    by_contra! hlt
    exact (not_lt.mpr (pow_le_pow_of_le_one hq.le hq1.le hlt)) (h1.trans hrN)
  have he := (measure_mono (ball_subset_ball h2)).trans (bound n hN z)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity),← Real.mul_rpow (by positivity) hr0.le]
  exact Real.rpow_le_rpow (by positivity) ((le_inv_mul_iff₀ hq).mpr
    (by rw [mul_comm,← pow_succ];exact h1.le)) hu

theorem critical_unit {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ)
    {g : ℝ → ℂ} (hg : LocallyLipschitz g) (v : ℝ) :
    SmallBalls ((volume.restrict (Ioc v (v+1))).map (curve b 1 θ + g)) 1 := by
  let f := curve b 1 θ + g
  have hf : Continuous f := (continuous_curve hb zero_lt_one θ).add hg.continuous
  let I := Ioc v (v+1)
  let μ : Measure ℝ := volume.restrict I
  let : IsFiniteMeasure μ := ⟨by
    unfold μ I;rw [Measure.restrict_apply_univ];exact (isBounded_Ioc _ _).measure_lt_top⟩
  let ν := μ.map f
  intro t ht ht'
  obtain ⟨u,htu,hu⟩ := exists_between ht'
  have hu0 := ht.trans htu.le
  let q := b⁻¹
  have hb0 := zero_lt_one.trans hb
  have hq : 0 < q := inv_pos.mpr hb0
  have hq1 : q < 1 := (inv_lt_one₀ hb0).mpr hb
  let m := ⌈b⌉₊
  have hm' : b ≤ (m:ℝ) := Nat.le_ceil b
  have hm : 1 ≤ m := by exact_mod_cast hb.le.trans hm'
  have scale (l : ℕ) : q^l ≤ (m:ℝ)*q^(l+1) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm' (pow_nonneg hq.le _))
    unfold q;rw [pow_succ];field_simp
  obtain ⟨δ,hδ,cap⟩ := budget hq hq1 hu hm
  obtain ⟨D,squeeze⟩ := contracts hb θ hg v
  obtain ⟨M,hM,H⟩ := sparse hb θ v D δ hδ
  let bad (i : ℕ) (x : ℝ) := |partialSlope b θ x i| ≤ D
  let G (N : ℕ) := {x : ℝ | ∀ n ≥ N, (countBad bad 0 (n*M) x : ℝ) ≤ δ*((n*M:ℕ):ℝ)}
  have full : ∀ᵐ x ∂μ, x ∈ ⋃ N, G N := by
    filter_upwards [H] with x hx
    exact mem_iUnion.mpr (eventually_atTop.1 hx)
  have dom : ν ≤ Measure.sum (fun i => (μ.restrict (G i)).map f) := by
    have le : μ ≤ Measure.sum (fun i => μ.restrict (G i)) :=
      (Measure.restrict_eq_self_of_ae_mem full).symm.le.trans Measure.restrict_iUnion_le
    simpa only [Measure.map_sum hf.measurable.aemeasurable] using Measure.map_mono le hf.measurable
  apply (ae_mono dom)
  apply Measure.ae_sum_iff.mpr
  intro N
  let σ := (μ.restrict (G N)).map f
  have bound (n : ℕ) (hn : N ≤ n) (z : ℂ) :
      σ (ball z ((q^M)^n)) ≤ ENNReal.ofReal (((q^M)^n)^u) := by
    rw [← pow_mul,Nat.mul_comm M n]
    let J := n*M
    let S := (f ⁻¹' ball z (q^J) ∩ G N) ∩ I
    have step : ∀ i, 0 ≤ i → i < 0+J → ∀ x ∈ S, ¬bad i x → ∀ y ∈ S,
        |x-y| ≤ q^i → |x-y| ≤ q^(i+1)/2 := by
      rintro i _ hi x ⟨⟨hx,_⟩,hx'⟩ hs y ⟨⟨hy,_⟩,hy'⟩ hxy
      refine squeeze i x hx' (lt_of_not_ge hs) y hy' hxy ?_
      change dist (f y) (f x) ≤ 2*q^i
      have hxy' := (dist_triangle_right (f y) (f x) z).trans
        (add_le_add (mem_ball.mp hy).le (mem_ball.mp hx).le)
      rw [zero_add] at hi
      rw [two_mul]
      exact hxy'.trans (add_le_add (pow_le_pow_of_le_one hq.le hq1.le hi.le)
        (pow_le_pow_of_le_one hq.le hq1.le hi.le))
    have win : S ⊆ Icc v (v+q^0) := by
      rw [pow_zero]
      exact inter_subset_right.trans Ioc_subset_Icc_self
    have counts : ∀ x ∈ S, countBad bad 0 J x ≤ ⌊δ*J⌋₊ :=
      fun x hx => Nat.le_floor (hx.1.2 n hn)
    have tree := transverse_tree_bound m hm (fun i => q^i) scale bad S 0 J _ v win counts step
    rw [zero_add] at tree
    unfold σ μ
    rw [Measure.map_apply hf.measurable measurableSet_ball,
      Measure.restrict_apply (hf.measurable measurableSet_ball),Measure.restrict_apply' measurableSet_Ioc]
    exact tree.trans (cap J)
  have hqM := pow_pos hq M
  have hqM' := pow_lt_one₀ hq.le hq1 hM.ne'
  filter_upwards [local_compare ν σ] with z hz
  obtain ⟨C,hC,H⟩ := hz
  filter_upwards [H,(scale_zero (by norm_num : (0:ℝ) < 2)).eventually
      (interpolate σ hqM hqM' hu0 N bound z), absorb htu (C*((q^M)⁻¹^u)*2^u),
      self_mem_nhdsWithin] with r hr h h' hp
  refine hr.trans ((mul_le_mul_of_nonneg_left h hC.le).trans (le_trans ?_ h'))
  rw [Real.mul_rpow (by norm_num) (show 0 ≤ r from le_of_lt hp)]
  exact le_of_eq (by ring)


end Critical

/-- Transfer a unit-interval estimate to all bounded time sets. -/
theorem of_unit_intervals {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] {f : ℝ → X} (hf : Continuous f)
    {d : ℝ} (H : ∀ v : ℝ, SmallBalls ((volume.restrict (Ioc v (v+1))).map f) d) :
    IntervalInput f d := by
  intro R hR
  have hp : volume (Icc (-R) R) ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior volume
      (by rw [interior_Icc]; exact ⟨0,neg_lt_zero.mpr hR,hR⟩)).ne'
  apply (raw_iff hf (isBounded_Icc _ _) hp d).mpr
  let μ : Measure ℝ := volume.restrict (Icc (-R) R)
  let : IsFiniteMeasure μ := ⟨by
    unfold μ;rw [Measure.restrict_apply_univ];exact (isBounded_Icc _ _).measure_lt_top⟩
  let I (k : ℤ) := Ioc (k:ℝ) (k+1)
  have full : (⋃ k, I k) = univ := by
    refine eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨⌈x⌉-1,?_⟩)
    simp only [I,mem_Ioc,Int.cast_sub,Int.cast_one]
    constructor <;> linarith [Int.ceil_lt_add_one x,Int.le_ceil x]
  have dom : μ.map f ≤ Measure.sum (fun i => (volume.restrict (I i)).map f) := by
    have le : μ ≤ Measure.sum (fun i => volume.restrict (I i)) := by
      refine (Measure.restrict_le_self (μ := volume) (s := Icc (-R) R)).trans ?_
      simpa only [full,Measure.restrict_univ] using
        (Measure.restrict_iUnion_le (μ := volume) (s := I))
    simpa only [Measure.map_sum hf.measurable.aemeasurable] using Measure.map_mono le hf.measurable
  intro t _ ht
  apply (ae_mono dom)
  apply Measure.ae_sum_iff.mpr
  intro i
  let : IsFiniteMeasure (volume.restrict (I i)) := ⟨by
    rw [Measure.restrict_apply_univ];exact (isBounded_Ioc _ _).measure_lt_top⟩
  exact (H i).compare (μ.map f) ht

theorem critical_input : CriticalImageInput := by
  intro b hb θ g hg
  exact of_unit_intervals ((continuous_curve hb zero_lt_one θ).add hg.continuous)
    (Critical.critical_unit hb θ hg)

theorem critical_dimensions {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ)
    {g : ℝ → ℂ} (hg : LocallyLipschitz g) {E : Set ℝ} (hE : Bornology.IsBounded E)
    (hp : volume E ≠ 0) :
    Dimensions (curve b 1 θ + g) E 1 ∧ Dimensions (track (curve b 1 θ + g)) E 1 := by
  have H := (critical_input b hb θ g hg).restrict
    ((continuous_curve hb zero_lt_one θ).add hg.continuous) hE hp
  exact ⟨image_endpoint_of_mass hb le_rfl θ hg hE hp H,
    graph_endpoint_dimensions hb le_rfl θ hg hE hp⟩

theorem theoremA_iff_rough_graph : TheoremA ↔ RoughGraphInput := by
  rw [theoremA_iff_two_inputs]
  exact ⟨And.left,fun h => ⟨h,critical_input⟩⟩

end ComplexWeierstrass
