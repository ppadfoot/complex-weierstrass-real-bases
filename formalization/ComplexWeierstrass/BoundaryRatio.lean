import ComplexWeierstrass.ResponseMass
import ComplexWeierstrass.BoundaryFrequency

/-! At arbitrarily deep levels a positive fraction of points retain almost the exact height ratio. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {d L q t : ℝ}

def ballMass (b l : ℝ) (z : Base) (r : ℝ) :=
  (Fibres.length.map (planar b l z.1)).real (closedBall (planar b l z.1 z.2) r)

theorem ballMass_meas (b l r : ℝ) : Measurable (fun z : Base => ballMass b l z r) :=
  height_test_measurable ..

theorem ballMass_mono (b l : ℝ) (z : Base) : Monotone (ballMass b l z) :=
  fun _ _ h => measureReal_mono (closedBall_subset_closedBall h)

def returnsAt (b l q L : ℝ) (j : ℕ) :=
  {z : Base | Real.exp (-L)*ballMass b l z (q^j) ≤ ballMass b l z (q^(j+1))}

theorem returnsAt_meas (b l q L : ℝ) (j : ℕ) : MeasurableSet (returnsAt b l q L j) :=
  measurableSet_le (measurable_const.mul (ballMass_meas ..)) (ballMass_meas ..)

theorem ratios (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (ht : t = exponent P b l) (pd : 0 < d) (pL : 0 < L)
    (pq : 0 < q) (hq : q < 1) (gap : t*(-Real.log q) < L*(1-2*d)) :
    ∃ᶠ j in atTop, d ≤ (P.prod Fibres.length).real (returnsAt b l q L j) := by
  let E := returnsAt b l q L
  have me (j : ℕ) : MeasurableSet (E j) := returnsAt_meas ..
  have cnt (n : ℕ) : Measurable (countGood E n) := by
    exact Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (me j)
  apply frequent_event me pd
  apply (Measure.ae_prod_iff_ae_ae (by
    simp only [eventually_atTop,ofPred_exists,ofPred_forall]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const (cnt k))).mpr
  filter_upwards [exact_height hb hl hl' erg inv] with V hV
  let F := planar b l V
  let σ := Fibres.length.map F
  have m : AEMeasurable F Fibres.length := (measurable_planar ..).aemeasurable
  have exactV : Exact σ t := ht.symm ▸ hV Fibres.length Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [ae_of_ae_map m exactV,ae_of_ae_map m (Takagi.ae_positive_balls σ)] with x hx pos
  have hp (r : ℝ) (pr : 0 < r) : 0 < σ (closedBall (F x) r) :=
    (pos _ pr).trans_le (measure_mono ball_subset_closedBall)
  apply frequency_of_rate (m:=fun j => ballMass b l (V,x) (q^j)) pL gap
    (fun j => ENNReal.toReal_pos (hp _ (pow_pos pq j)).ne' (measure_ne_top _ _))
    (fun _ _ h => ballMass_mono _ _ _ (pow_le_pow_of_le_one pq.le hq.le h))
    (closed_rate hx hp pq hq)
  exact fun j h => h

def valid (b l p h r s C : ℝ) :=
  {z : Base | z.2 ∈ Icc h 1 ∧ s*ballMass b l z (C*p) ≤ ballMass b l z (p*(r/8))}

theorem valid_meas (b l p h r s C : ℝ) : MeasurableSet (valid b l p h r s C) :=
  (measurable_snd measurableSet_Icc).inter
    (measurableSet_le (measurable_const.mul (ballMass_meas ..)) (ballMass_meas ..))

theorem trim_time (hb : 1 < b) (pd : 0 < d) :
    ∀ᶠ m : ℕ in atTop, 1-d ≤ (P.prod Fibres.length).real (univ ×ˢ Icc (b^m)⁻¹ 1) := by
  have mem : ∀ᵐ x ∂Fibres.length, x ∈ Ioc (0:ℝ) 1 := by
    rw [Fibres.length,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  apply large_tol (sub_lt_self _ pd)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=P)).ae mem] with z hz
  have h := (tendsto_pow_atTop_atTop_of_one_lt hb).inv_tendsto_atTop
  filter_upwards [h.eventually (gt_mem_nhds hz.1)] with m hm
  exact ⟨mem_univ _,(le_of_lt hm),hz.2⟩



theorem frequent_ratios (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (ht : t = exponent P b l) (pd : 0 < d) (pL : 0 < L)
    {C r : ℝ} {a k : ℕ} (pa : 0 < a) (hc : C*l^k ≤ 1) (hr : l^a ≤ l^k*(r/8))
    (gap : t*(-Real.log (l^a)) < L*(1-2*d)) :
    ∃ᶠ m : ℕ in atTop, d/2 ≤ (P.prod Fibres.length).real
      (valid b l (l^m) (b^m)⁻¹ r (Real.exp (-L)) C) := by
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have pq := pow_pos pl a
  have hits := ratios hb hl hl' erg inv ht pd pL pq (pow_lt_one₀ pl.le hl' pa.ne') gap
  rw [frequently_atTop] at hits ⊢
  intro M
  obtain ⟨N,hN⟩ := eventually_atTop.mp (trim_time (P:=P) hb (half_pos pd))
  obtain ⟨j,hj,big⟩ := hits (max M N)
  let m := k+a*j
  have ge : j ≤ m := le_trans (Nat.le_mul_of_pos_left j pa) (Nat.le_add_left _ _)
  have he : l^m = l^k * (l^a)^j := by rw [← pow_mul,← pow_add]
  have h₁ : C*l^m ≤ (l^a)^j := by
    rw [he,← mul_assoc];exact mul_le_of_le_one_left (by positivity) hc
  have h₂ : (l^a)^(j+1) ≤ l^m*(r/8) := by
    rw [he,pow_succ,mul_comm (l^k),mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have small := hN m (((le_max_right M N).trans hj).trans ge)
  refine ⟨m,((le_max_left M N).trans hj).trans ge,?_⟩
  have H := real_inter_bound (μ:=P.prod Fibres.length) (returnsAt_meas b l (l^a) L j)
    (MeasurableSet.univ.prod (measurableSet_Icc (a:=(b^m)⁻¹) (b:=(1:ℝ))))
  refine le_trans (by linarith : d/2 ≤ (P.prod Fibres.length).real
    (returnsAt b l (l^a) L j ∩ univ ×ˢ Icc (b^m)⁻¹ 1)) (measureReal_mono ?_)
  intro z hz
  exact ⟨hz.2.2,(mul_le_mul_of_nonneg_left (ballMass_mono b l z h₁) (Real.exp_pos _).le).trans
    (le_trans hz.1 (ballMass_mono b l z h₂))⟩

end ComplexWeierstrass.Boundary
