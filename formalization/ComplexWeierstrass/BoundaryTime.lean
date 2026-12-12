import ComplexWeierstrass.ResponseTypicalCaps

/-! Relative mass of time intervals at a much deeper height scale. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Return Takagi
variable {P : Measure PhaseTorus} [IsProbabilityMeasure P]

def prefixInfo (b l : ℝ) (N m : ℕ) (V : PhaseTorus) :=
  ∑ j ∈ Finset.range N, step b l (fun k => l^k) (m-j) (phaseShift^[j] V)

theorem prefix_meas (hb : 1 < b) (l : ℝ) (N m : ℕ) : Measurable (prefixInfo b l N m) :=
  Finset.measurable_fun_sum _ fun j _ => (step_meas hb l _ _).comp
    (phaseShift.continuous.iterate j).measurable

theorem prefix_identity (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) {N m : ℕ} (hm : N ≤ m) :
    prefixInfo b l N m V =
      Real.log (mass b l (phaseShift^[N] V) (l^(m-N))) - Real.log (mass b l V (l^m)) := by
  have hl₀ := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  let f (j : ℕ) := Real.log (mass b l (phaseShift^[j] V) (l^(m-j)))
  have he (j : ℕ) (hj : j ∈ Finset.range N) :
      step b l (fun k => l^k) (m-j) (phaseShift^[j] V) = f (j+1) - f j := by
    have h := Finset.mem_range.mp hj
    have e : l^(m-j) = l*l^(m-(j+1)) := by
      conv_lhs => rw [show m-j=m-(j+1)+1 by omega,pow_succ']
    unfold f
    rw [Function.iterate_succ_apply',zoom_mass hb hl hl',← e,
      Real.log_mul (zero_lt_one.trans hb).ne'
        (mass_pos hb.le 0 (hit_pos hb hl hl' (pow_pos hl₀ _) _)).ne']
    rfl
  rw [prefixInfo,Finset.sum_congr rfl he,Finset.sum_range_sub]
  simp [f]

theorem iter_mass (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (N : ℕ) (r : ℝ) :
    mass b l (phaseShift^[N] V) r = b^N * (time (b^N) 0).real (hit b l V (l^N*r)) := by
  have pb := pow_pos (zero_lt_one.trans hb) N
  have pl := pow_pos ((inv_pos.mpr (zero_lt_one.trans hb)).trans hl) N
  let f := (hit b l (phaseShift^[N] V) r).indicator (Return.weight 1 0)
  have he (u : ℝ) : f (b^N • u) = (hit b l V (l^N*r)).indicator (Return.weight (b^N) 0) u := by
    have eq : u ∈ hit b l V (l^N*r) ↔ b^N*u ∈ hit b l (phaseShift^[N] V) r := by
      simp only [hit,mem_preimage,mem_closedBall,dist_zero_right]
      rw [iterated_zoom hb hl hl' V N,norm_smul,Real.norm_of_nonneg pl.le,mul_le_mul_iff_right₀ pl]
    unfold f
    rw [smul_eq_mul]
    by_cases h : u ∈ hit b l V (l^N*r)
    · rw [indicator_of_mem (eq.mp h),indicator_of_mem h];simp [Return.weight]
    rw [indicator_of_notMem (mt eq.mpr h),indicator_of_notMem h]
  have hi := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ) f (b^N) (hR:=pb.le)
  simp_rw [he] at hi
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at hi
  rw [mass,time_apply _ _ (hit_meas ..),time_apply _ _ (hit_meas ..),hi,
    mul_inv_cancel_left₀ pb.ne']

theorem prefix_limit (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    {A : ℝ} (ha : rate P b l < A) :
    ∀ᵐ V ∂P, ∀ᶠ N : ℕ in atTop, ∀ᶠ m : ℕ in atTop, prefixInfo b l N m V < N*A := by
  have hp := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have ht : Tendsto (fun n : ℕ => l^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hl',
      .of_forall fun _ => pow_pos hp _⟩
  let f := limit b l (fun n => l^n)
  have hx := ae_step hb hl hl' ht (pow_pos hp) inv
  have ms : Measurable f := limit_meas hb l _
  have bound : ∀ᵐ V ∂P, |f V| ≤ Real.log b := by
    filter_upwards [hx] with V hV
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hV)
      (.of_forall fun n => info_bounded hb 0 (hit_meas ..) (hit_pos hb hl hl' (pow_pos hp n) V))
  have hi := Integrable.of_bound ms.aestronglyMeasurable (Real.log b)
    (by simpa only [Real.norm_eq_abs] using bound)
  have allj := ae_all_iff.mpr fun j : ℕ => (erg.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae hx
  filter_upwards [allj,ergodic_timeMean erg ms hi] with V hV av
  filter_upwards [av.eventually (gt_mem_nhds ha),eventually_gt_atTop (0:ℕ)] with N hN pN
  let L := ∑ j ∈ Finset.range N, f (phaseShift^[j] V)
  have low : L < N*A := by
    change L / (N:ℝ) < A at hN
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < (N:ℝ))).mp hN
  have hh : Tendsto (fun m => prefixInfo b l N m V) atTop (𝓝 L) :=
    tendsto_finsetSum _ fun j _ => (hV j).comp (tendsto_sub_atTop_nat j)
  exact hh.eventually (gt_mem_nhds low)

end ComplexWeierstrass.Boundary
