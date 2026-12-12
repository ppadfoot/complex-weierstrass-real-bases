import ComplexWeierstrass.UniformDensity

/-! A dominated submeasure with uniform conditional bounds and with
arbitrarily large retained mass. -/
noncomputable section
namespace ComplexWeierstrass.Shear
open Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Slicing
open scoped ENNReal Topology ProbabilityTheory

variable (σ : Measure ℝ) [IsProbabilityMeasure σ] (κ : Kernel ℝ Plane) [IsMarkovKernel κ]
    {h s t d : ℝ}

def window (h s : ℝ) (j : ℕ) :=
  {z : Point | z.1 ∈ good σ h j ∧ z.2 ∈ good (κ z.1) s j}

theorem measurable_window (h s : ℝ) (j : ℕ) : MeasurableSet (window σ κ h s j) :=
  (measurable_fst (good_meas σ h j)).inter (measurable_good κ s j)

theorem restrict_window (h s : ℝ) (j : ℕ) :
    σ.restrict (good σ h j) ⊗ₘ cap κ s j =
      (σ ⊗ₘ κ).restrict (window σ κ h s j) := by
  ext A mA
  have hw := measurable_window σ κ h s j
  rw [Measure.restrict_apply mA,Measure.compProd_apply (mA.inter hw),Measure.compProd_apply mA,
    ← lintegral_indicator (good_meas σ h j)]
  apply lintegral_congr
  intro x
  have hA := measurable_prodMk_left (x:=x) mA
  by_cases hx : x ∈ good σ h j
  · rw [indicator_of_mem hx,cap_apply,Measure.restrict_apply hA]
    congr 1
    ext y
    simp [window,hx]
  · have e : Prod.mk x ⁻¹' (A ∩ window σ κ h s j) = ∅ := by
      ext y
      simp [window,hx]
    rw [indicator_of_notMem hx,e,measure_empty]

theorem retained (hh : 0 ≤ h) (hd : h < d) (hs : 0 ≤ s)
    (ht : s < t ∨ (s = 0 ∧ t = 0))
    (hσ : SmallBalls σ d) (hκ : ∀ᵐ x ∂σ, SmallBalls (κ x) t)
    {m : ℝ} (hm : m < 1) :
    ∃ j, m < ((σ.restrict (good σ h j)) ⊗ₘ cap κ s j).real univ := by
  let G := window σ κ h s
  have hi : Monotone G := by
    intro i j hij z hz
    exact ⟨good_mono σ h hij hz.1,good_mono (κ z.1) s hij hz.2⟩
  have he : ∀ᵐ z ∂σ ⊗ₘ κ, z ∈ ⋃ j, G j := by
    apply (Measure.ae_compProd_iff (MeasurableSet.iUnion (measurable_window σ κ h s))).mpr
    filter_upwards [good_full hh (Or.inr ⟨hd,hσ⟩),hκ] with x hx hK
    obtain ⟨i,hi⟩ := hx
    have H : s=0 ∨ (s<t ∧ SmallBalls (κ x) t) :=
      ht.elim (fun h => Or.inr ⟨h,hK⟩) (fun h => Or.inl h.1)
    filter_upwards [good_full hs H] with y hy
    obtain ⟨j,hj⟩ := hy
    exact mem_iUnion.mpr ⟨max i j,good_mono σ h (le_max_left _ _) hi,
      good_mono (κ x) s (le_max_right _ _) hj⟩
  have htend := tendsto_measure_iUnion_atTop (μ:=σ ⊗ₘ κ) hi
  rw [show (σ ⊗ₘ κ) (⋃ j, G j)=1 by
    rw [← Measure.restrict_apply_univ,Measure.restrict_eq_self_of_ae_mem he,measure_univ]] at htend
  have ht' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend
  rw [ENNReal.toReal_one] at ht'
  obtain ⟨j,hj⟩ := (ht'.eventually (eventually_gt_nhds hm)).exists
  refine ⟨j,?_⟩
  rw [restrict_window,Measure.real_def,Measure.restrict_apply_univ]
  exact hj

theorem time_control (hh : 0 ≤ h) (j : ℕ) :
    TimeBound (σ.restrict (good σ h j)) (Fibres.cost h j) h :=
  ⟨(Measure.restrict_le_self _).trans prob_le_one,good_bound σ hh j⟩

end ComplexWeierstrass.Shear
