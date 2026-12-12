import ComplexWeierstrass.Progression

/-! A finite collection of choices for each window and a lower bound
on the total score along every accepted path. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Set Metric Filter MeasureTheory
open scoped ENNReal Topology Classical

def firstDepth (b : ℝ) (K : ℕ) := windowStart (Real.log b) K
def lastDepth (l : ℝ) (K : ℕ) := windowStop (-Real.log l) K
def depth (b : ℝ) (K e m : ℕ) (j : ℕ) := points (firstDepth b K) e m j
def countSteps (b l : ℝ) (K e m : ℕ) := steps (firstDepth b K) (lastDepth l K) e m
def charge (b l C t : ℝ) (θ : ℕ → ℝ) (m n : ℕ) (x : ℝ) :=
  blockValue m (t*(-Real.log l)) (state b θ n x ∈ passes b l C t m)
def pathOK (b l C t w : ℝ) (θ : ℕ → ℝ) (K m e : ℕ) (x : ℝ) : Prop :=
  (∀ j ≤ countSteps b l K e m,
    depth b K e m j ∈ Finset.Ico (firstDepth b K) (lastDepth l K)) ∧
  K*w ≤ ∑ j ∈ Finset.range (countSteps b l K e m), charge b l C t θ m (depth b K e m j) x

theorem log_order {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) :
    0 < -Real.log l ∧ -Real.log l < Real.log b := by
  have hp := inv_pos.mpr (zero_lt_one.trans hb)
  have h := Real.log_lt_log hp hl
  rw [Real.log_inv] at h
  exact ⟨neg_pos.mpr (Real.log_neg (hp.trans hl) hl'),by linarith⟩

theorem paths {b l C d t w : ℝ} (hb : 1 < b) (hl : b⁻¹ < l)
    (hl' : l < 1) (hC : 0 < C) (ht : 0 < t) (ht' : t < d) (H : StationaryHeight b l d)
    (hw : w < t*(-Real.log l)*((-Real.log l)⁻¹-(Real.log b)⁻¹)) :
    ∃ ms : Finset ℕ, (∀ m ∈ ms, 0 < m) ∧ ∀ θ v,
      ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ᶠ K : ℕ in atTop,
        ∃ m ∈ ms, ∃ e ∈ Finset.range m, pathOK b l C t w θ K m e x := by
  obtain ⟨hB,hBA⟩ := log_order hb hl hl'
  let A := Real.log b
  let B := -Real.log l
  let D := t*B
  have hD : 0 < D := mul_pos ht hB
  have limit : Tendsto (fun p : ℝ => (p*(D+8)-8)*(B⁻¹-A⁻¹)) (𝓝[<] 1) (𝓝 (D*(B⁻¹-A⁻¹))) := by
    have hc : Continuous (fun p : ℝ => (p*(D+8)-8)*(B⁻¹-A⁻¹)) := by fun_prop
    simpa only [one_mul,add_sub_cancel_right] using (hc.continuousWithinAt (s:=Iio (1:ℝ)) (x:=1)).tendsto
  obtain ⟨p,hp',hp,hp1⟩ := ((limit.eventually (eventually_gt_nhds hw)).and
    (show ∀ᶠ p in 𝓝[<] (1:ℝ), p ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsLT zero_lt_one)).exists
  obtain ⟨ms,positive,visits⟩ := finite_passes hb hl hl' hC ht' H hp hp1 hB hBA
  refine ⟨ms,positive,fun θ v => ?_⟩
  let V : PhaseTorus := fun j => ↑(extend θ j)
  have ready : ∀ᶠ K in atTop, ∀ m ∈ ms, m ≤ windowStop B K - windowStart A K ∧
      K*w ≤ (p*(D+8)-8)*((windowStop B K-windowStart A K:ℕ):ℝ) - (2*p+1)*m*(D+8) := by
    rw [Finset.eventually_all]
    exact fun m _ => ((width_growth hB hBA).eventually (eventually_ge_atTop m)).and
      (progression_limit hB hBA hp' m)
  filter_upwards [visits V v] with x hx
  filter_upwards [hx,ready] with K hk hK
  obtain ⟨m,hm,h⟩ := hk
  let P (n : ℕ) := state b θ n x ∈ passes b l C t m
  have htst : p*((windowStop B K-windowStart A K:ℕ):ℝ) <
      (((Finset.Ico (windowStart A K) (windowStop B K)).filter P).card:ℝ) := by
    simpa only [P,V,phase_state hb] using h
  obtain ⟨e,he,inside,high⟩ := progression_score (positive m hm) (hK m hm).1 P hp.le hD htst
  exact ⟨m,hm,e,Finset.mem_range.mpr he,inside,(hK m hm).2.trans high⟩

theorem depth_succ (b : ℝ) (K e m j : ℕ) :
    depth b K e m (j+1) = depth b K e m j+m := by
  unfold depth points
  simp only [Nat.succ_mul,add_assoc]

theorem radius_anti {b : ℝ} (hb : 1 < b) : Antitone (radius b) := by
  have hp := zero_lt_one.trans hb
  intro i j hij
  unfold radius
  gcongr
  exact hb.le

end ComplexWeierstrass.Transfer
