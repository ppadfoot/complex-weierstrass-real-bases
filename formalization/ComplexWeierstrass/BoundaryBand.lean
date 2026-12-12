import ComplexWeierstrass.Escape

/-! A two-sided probability estimate for the variance-normalized drift.
Adapted from the proof of Weierstrass.CriticalRay.critical_drift_anticoncentration. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.CriticalRay MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

local instance (B : ℂ) : MeasurableSpace (complexPhaseGroup B) := borel _
local instance (B : ℂ) : BorelSpace (complexPhaseGroup B) := ⟨rfl⟩

private theorem continuous_driftBlock (B : ℂ) (ω : PhaseTorus) (s : Finset ℤ) (w : ℤ → ℝ) :
    Continuous (driftBlock B ω s w) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      ((continuous_apply (i : ℤ)).comp (continuous_const.add continuous_subtype_val))))))

def sigma (s : Finset ℤ) (w : ℤ → ℝ) := Real.sqrt (2*∑ i : s, (w i)^2)

theorem normalized_band {B : ℂ} (hb : 1 < ‖B‖)
    (μ : Measure (complexPhaseGroup B)) [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ (s : Finset ℤ) (w : ℤ → ℝ) (ω : PhaseTorus), N ≤ s.card →
      (∀ i ∈ s, |w i| ≤ 1) → η*s.card ≤ ∑ i : s, (w i)^2 →
      μ.real {z | |driftBlock B ω s w z / sigma s w| ≤ C⁻¹ ∨
        C ≤ |driftBlock B ω s w z / sigma s w|} < ε := by
  classical
  by_contra! h
  choose s w ω hn hw hmass hbad using fun n : ℕ =>
    h ((n:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (n+1)
  let σ (n : ℕ) := Real.sqrt (2*∑ i : s n, (w n i)^2)
  have hcard (n : ℕ) : (n:ℝ)+1 ≤ ((s n).card:ℝ) := by exact_mod_cast hn n
  have hpos (n : ℕ) : 0 < σ n := by
    apply Real.sqrt_pos.mpr
    have hnpos : 0 < ((s n).card:ℝ) := by linarith [hcard n, Nat.cast_nonneg (α := ℝ) n]
    linarith [mul_pos hη hnpos, hmass n]
  have hvar (n : ℕ) : 2*(∑ i : s n, (w n i)^2) = (σ n)^2 := (Real.sq_sqrt (by positivity)).symm
  have lim : Tendsto σ atTop atTop := by
    apply Real.tendsto_sqrt_atTop.comp
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.const_mul_atTop hη)
    intro n
    have hh : η*(n:ℝ) ≤ η*((s n).card:ℝ) := by gcongr; exact (Nat.le_succ n).trans (hn n)
    linarith [hmass n, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (s n).card)]
  have budget (n : ℕ) : ((s n).card:ℝ)+1 ≤ η⁻¹*(σ n)^2 := by
    rw [← hvar, inv_mul_eq_div, le_div_iff₀ hη]
    have h1 : (1:ℝ) ≤ (s n).card := by linarith [hcard n, Nat.cast_nonneg (α := ℝ) n]
    have hηn := mul_le_mul_of_nonneg_left h1 hη.le
    nlinarith only [hηn, hmass n]
  let F (n : ℕ) (z : complexPhaseGroup B) := driftBlock B (ω n) (s n) (w n) z/σ n
  have cf (n : ℕ) : Continuous (F n) := (continuous_driftBlock _ _ _ _).div_const _
  let ν (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨μ.map (F n), Measure.isProbabilityMeasure_map (cf n).measurable.aemeasurable⟩
  have finite (n k : ℕ) : Integrable (fun x : ℝ ↦ x^k) (ν n : Measure ℝ) := by
    apply (integrable_map_measure (by fun_prop) (cf n).measurable.aemeasurable).mpr
    exact ((cf n).pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mom (k : ℕ) : Tendsto (fun n ↦ ∫ x : ℝ, x^k ∂(ν n : Measure ℝ)) atTop
      (𝓝 (∫ x, x^k ∂gaussianReal 0 1)) := by
    have eq (n : ℕ) : (∫ x : ℝ, x^k ∂(ν n : Measure ℝ)) = ∫ z, (F n z)^k ∂μ :=
      integral_map (cf n).measurable.aemeasurable (by fun_prop)
    simp_rw [eq]
    exact normalized_drift_moments hb μ ω s w σ hw hpos hvar lim (inv_pos.mpr hη) budget k
  have grows : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) (a:=(n:ℝ))) tendsto_natCast_atTop_atTop
  have sm := shrinking_band_of_gaussian_moments ν finite mom grows.inv_tendsto_atTop
    _ (half_pos hε)
  let M := (∫ x : ℝ, x^2 ∂gaussianReal 0 1)+1
  have bound := (mom 2).eventually (gt_mem_nhds (show (∫ x : ℝ, x^2 ∂gaussianReal 0 1) < M by
    unfold M;linarith))
  have L := grows.eventually (eventually_gt_atTop (M/(ε/2)))
  obtain ⟨n,hsm,hbnd,hL⟩ := (sm.and (bound.and L)).exists
  have hi := hsm 0
  rw [zero_sub,zero_add] at hi
  let I := Icc (-((n:ℝ)+1)⁻¹) ((n:ℝ)+1)⁻¹
  let J := {x : ℝ | (n:ℝ)+1 ≤ x^2}
  have large := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x : ℝ => sq_nonneg x) (finite n 2) ((n:ℝ)+1)
  have tail : (ν n : Measure ℝ).real J < ε/2 := by
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (n:ℝ)+1)).mp
    exact (large.trans_lt hbnd).trans ((div_lt_iff₀ (half_pos hε)).mp hL)
  have H := (measureReal_union_le (μ:=(ν n : Measure ℝ)) I J).trans_lt
    (by change (ν n : Measure ℝ).real I < ε/2 at hi
        linarith : _ < ε)
  have m : MeasurableSet J := measurableSet_le measurable_const (by fun_prop)
  change (μ.map (F n)).real (I ∪ J) < ε at H
  rw [measureReal_def,Measure.map_apply (cf n).measurable (measurableSet_Icc.union m)] at H
  refine H.not_ge ((hbad n).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)))
  intro z hz
  change |F n z| ≤ ((n:ℝ)+1)⁻¹ ∨ (n:ℝ)+1 ≤ |F n z| at hz
  rcases hz with h|h
  · exact Or.inl (abs_le.mp h)
  · apply Or.inr
    change (n:ℝ)+1 ≤ (F n z)^2
    have hh : 1 ≤ |F n z| := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    nlinarith [sq_abs (F n z)]

end ComplexWeierstrass.Boundary
