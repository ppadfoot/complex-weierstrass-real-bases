import ComplexWeierstrass.CellCollision

/-! Section 7(i) in the plane, with arbitrary positive horizontal
dimension and only a lower exponent on each vertical conditional. -/
noncomputable section
namespace ComplexWeierstrass.Shear
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Noise
open scoped ENNReal Topology ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] {ω : Measure X} [IsProbabilityMeasure ω]
    {Z : X → Plane} {ζ η : Measure Point} [IsFiniteMeasure ζ]
    [IsProbabilityMeasure η] {t s K : ℝ}

theorem gain_of_mean (hZ : Measurable Z) (dom : ζ ≤ η) (ht : 0 ≤ t)
    (gap : t < ζ.real univ*s)
    (avg : ∀ R : ℝ, 1 ≤ R → (∫ w, collisions ζ R (Z w) ∂ω) ≤ K * R^(-s)) :
    EntropyGain ω Z η t := by
  let L := Real.log 2
  have pos : 0 < L := Real.log_pos (by norm_num)
  let C (n : ℕ) (w : X) := Real.exp 1 * collisions ζ (2^n) (Z w)
  have nn (n : ℕ) (w : X) : 0 ≤ C n w :=
    mul_nonneg (Real.exp_pos _).le (collisions_nonneg _ _ _)
  have hi (n : ℕ) : Integrable (C n) ω :=
    (collisions_integrable ζ hZ (2^n)).const_mul _
  have E (n : ℕ) : ∫ w, C n w ∂ω ≤ Real.exp 1*K * Real.exp (-(n:ℝ)*(s*L)) := by
    unfold C
    rw [integral_const_mul,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((avg _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans_eq ?_)
      (Real.exp_pos _).le
    rw [Real.rpow_def_of_pos (by positivity),Real.log_pow]
    unfold L
    congr 2
    ring
  have hm : 0 < ζ.real univ :=
    (measureReal_nonneg (μ:=ζ) (s:=univ)).lt_of_ne (by intro h;rw [← h,zero_mul] at gap;linarith)
  have H := mul_lt_mul_of_pos_right gap pos
  rw [mul_assoc] at H
  obtain ⟨d,hd,h⟩ := strict_gain ω C nn hi (mul_nonneg ht pos.le) hm H E
  refine ⟨d/L,(lt_div_iff₀ pos).mpr hd,?_⟩
  filter_upwards [h] with w hw
  filter_upwards [hw] with n hn
  intro ι _ A mA dis full diameter
  rw [div_mul_cancel₀ _ pos.ne']
  refine hn (fun i => η.real (A i)) (fun i => ζ.real (A i)) (fun _ => measureReal_nonneg)
    (fun i => ENNReal.toReal_mono (measure_ne_top _ _) (dom _)) ?_ ?_ ?_
  · rw [total_mass mA dis full,probReal_univ]
  · exact (total_mass mA dis ((Measure.absolutelyContinuous_of_le dom).ae_le full)).ge
  · exact cell_bound (Z w) (by positivity : 0 < (2:ℝ)^n) ζ mA dis diameter

variable [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
    {σ : Measure ℝ} [IsProbabilityMeasure σ] {κ : Kernel ℝ Plane} [IsMarkovKernel κ]
    {d β : ℝ}

/-- The pair and entropy steps are both included. There is a single
exceptional set of slopes for all finite partitions at each fine scale. -/
theorem gain (hZ : Continuous Z) (M : GaussianMoment ω Z β) (ht : 0 ≤ t) (hb : t < β)
    (hd : 0 < d) (hσ : SmallBalls σ d) (hκ : ∀ᵐ x ∂σ, SmallBalls (κ x) t) :
    EntropyGain ω Z (σ ⊗ₘ κ) t := by
  obtain ⟨p,_,C,hC,hM⟩ := M
  obtain ⟨h,hh,hh'⟩ := exists_between hd
  obtain ⟨r⟩ := rates ht hb hh p
  have hs := ht.trans_lt r.strict
  obtain ⟨j,hj⟩ := retained σ κ hh.le hh' r.τpos r.τsmall hσ hκ ((div_lt_one hs).mpr r.strict)
  have dom : σ.restrict (good σ h j) ⊗ₘ cap κ r.τ j ≤ σ ⊗ₘ κ := by
    rw [restrict_window];exact Measure.restrict_le_self
  let A := Fibres.cost h j
  let B := (Fibres.cost r.τ j+1)*2^r.τ
  have hB : 0 < B := by have := Fibres.cost_pos r.τ j; unfold B;positivity
  refine gain_of_mean (ω:=ω) (K:=cost B+C+A*cost B) hZ.measurable dom ht
    ((div_lt_iff₀ hs).mp hj) ?_
  intro R hR
  exact averaged_rate hZ hR r (ht.trans_lt hb) (Fibres.cost_pos h j) hB hC hM
    (time_control σ hh.le j) (cap_bound κ r.τpos j R hR)

theorem past_gain {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p) (V : PhaseTorus) (x : ℝ)
    (ht : 0 ≤ t) (ht' : t < 2) (hd : 0 < d)
    (hσ : SmallBalls σ d) (hκ : ∀ᵐ u ∂σ, SmallBalls (κ u) t) :
    EntropyGain (Past.law b) (Past.vector b l V x) (σ ⊗ₘ κ) t := by
  obtain ⟨β,hβ,hβ'⟩ := exists_between ht'
  have h := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hq := inv_pos.mpr (zero_lt_one.trans h)
  have hq' := inv_lt_one_of_one_lt₀ h
  have hD := sub_pos.mpr hq'
  have H := Past.past_branching hb hl hl' E hp V x
  exact gain H.1 (gaussian_moment H hq hq' (by positivity) (by positivity) hβ') ht hβ hd hσ hκ

end ComplexWeierstrass.Shear
