import ComplexWeierstrass.StationaryReturns
import Takagi.WindowProgression

/-! Compactness and the selection of a residue class in a physical
window. A single finite list of block lengths works for all phases. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Set Metric Filter MeasureTheory
open scoped ENNReal Topology Classical

private theorem large_mass {P : Measure PhaseTorus} [IsProbabilityMeasure P]
    (G : ℕ → Set PhaseTorus) (h : ∀ᵐ V ∂P, ∀ᶠ n in atTop, V ∈ G n)
    {p : ℝ≥0∞} (hp : p < 1) : ∃ n, p < P (G (n+1)) := by
  let D (j : ℕ) := {V | ∀ n ≥ j, V ∈ G n}
  have inc : Monotone D := fun _ _ hij _ hv k hk => hv k (hij.trans hk)
  have he : ∀ᵐ V ∂P, V ∈ ⋃ j, D j :=
    h.mono fun _ hv => mem_iUnion.mpr (eventually_atTop.mp hv)
  have ht := tendsto_measure_iUnion_atTop (μ:=P) inc
  rw [show P (⋃ j, D j)=1 by
    rw [← Measure.restrict_apply_univ,Measure.restrict_eq_self_of_ae_mem he,measure_univ]] at ht
  obtain ⟨j,hj⟩ := (ht.eventually (eventually_gt_nhds hp)).exists
  exact ⟨j,hj.trans_le (measure_mono (show D j ⊆ G (j+1) from fun _ hv => hv _ (by omega)))⟩

theorem finite_passes {b l C d t p : ℝ} (hb : 1 < b) (hl : b⁻¹ < l)
    (hl' : l < 1) (hC : 0 < C) (ht : t < d) (H : StationaryHeight b l d)
    (hp : 0 < p) (hp1 : p < 1) {A B : ℝ} (hB : 0 < B) (hBA : B < A) :
    ∃ ms : Finset ℕ, (∀ m ∈ ms, 0 < m) ∧ ∀ V v,
      ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ᶠ K : ℕ in atTop,
        let L := windowStart A K
        let R := windowStop B K
        ∃ m ∈ ms, p*((R-L:ℕ):ℝ) <
          (((Finset.Ico L R).filter (fun j => physicalPhase b V x j ∈ passes b l C t m)).card:ℝ) := by
  let _ : MetricSpace PhaseTorus := TopologicalSpace.metrizableSpaceMetric PhaseTorus
  let G (j : ℕ) := passes b l C t (j+1)
  have op (j : ℕ) : IsOpen (G j) := passes_open hb hl hl' _ _ _
  have cover (P : ProbabilityMeasure PhaseTorus) (hP : P ∈ stationaryLaws b) :
      ∃ j, ENNReal.ofReal p < (P : Measure PhaseTorus) (G j) :=
    large_mass _ (stationary_passes hb hl hl' hC ht H hP) (ENNReal.ofReal_lt_one.mpr hp1)
  obtain ⟨ms,good⟩ := empirical_finite_good_scales (stationaryLaws b) univ
    (compact_stationary_laws b) isCompact_univ G op _ cover
  refine ⟨ms.image (·+1),?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    omega
  · intro V v
    filter_upwards [physical_window_stationarity hb hB hBA V v] with x cluster
    obtain ⟨_,_,order,_⟩ := GraphWindow.endpoint_limits (q:=1) (by decide) hB hBA
    filter_upwards [good (physicalWindowLaw b A B V x) (fun _ => mem_univ _) cluster,order] with K hk ho
    obtain ⟨j,hj,h⟩ := hk
    refine ⟨j+1,Finset.mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
    let S := Finset.Ico (windowStart A K) (windowStop B K)
    have hS : S.Nonempty := Finset.nonempty_Ico.mpr ho
    change ENNReal.ofReal p < (samplePhase S (physicalPhase b V x) : Measure PhaseTorus) (G j) at h
    rw [samplePhase_mass _ hS _ (op j).measurableSet,
        ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr hS.card_pos.ne'))
          (Or.inl (ENNReal.natCast_ne_top _))] at h
    have hr := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _)).mpr h
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,ENNReal.toReal_natCast,
      ENNReal.toReal_natCast,show S.card = windowStop B K-windowStart A K from Nat.card_Ico _ _] at hr
    exact hr

end ComplexWeierstrass.Transfer
