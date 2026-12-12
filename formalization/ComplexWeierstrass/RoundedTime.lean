import ComplexWeierstrass.MassGain
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Disintegration after rounding time. Removing light time bins gives
uniform control of conditional heights from joint rectangle estimates. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Shear
open scoped ENNReal Topology ProbabilityTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ} {Y : ℝ → Plane}
    {L : Set ℝ} {w B R : ℝ}

theorem atom_kernel (ma : Measurable a) (my : Measurable Y) (mL : MeasurableSet L)
    (support : ∀ᵐ x ∂μ, a x ∈ L) (hw : 0 < w) (hB : 0 ≤ B)
    (heavy : ∀ u ∈ L, w ≤ μ.real (a ⁻¹' {u}))
    (boxes : ∀ u ∈ L, ∀ z, μ.real ((a ⁻¹' {u}) ∩ (Y ⁻¹' box z R⁻¹)) ≤ w * B) :
    ∃ κ : Kernel ℝ Plane, IsFiniteKernel κ ∧
      μ.map (fun x => (a x,Y x)) = μ.map a ⊗ₘ κ ∧ ∀ u, bound (κ u) R B := by
  classical
  let η := μ.map (fun x => (a x,Y x))
  have eq : η.fst = μ.map a := by
    change (μ.map (fun x => (a x,Y x))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (ma.prodMk my)]
    rfl
  let κ := η.condKernel
  have he : μ.map a ⊗ₘ κ = η := by rw [← eq];exact η.disintegrate κ
  let K := Kernel.piecewise mL κ 0
  have e : κ =ᵐ[μ.map a] K := by
    filter_upwards [(ae_map_iff ma.aemeasurable mL).mpr support] with u hu
    change u ∈ L at hu
    simp only [K,Kernel.piecewise_apply,if_pos hu]
  refine ⟨K,inferInstance,he.symm.trans (Measure.compProd_congr e),fun u => ?_⟩
  rw [show K = _ from rfl,Kernel.piecewise_apply]
  by_cases hu : u ∈ L
  · rw [if_pos hu]
    refine ⟨by simp,fun z => ?_⟩
    have H := congrArg (fun ρ : Measure (ℝ × Plane) => ρ.real ({u} ×ˢ box z R⁻¹)) he
    simp only [Measure.real_def,Measure.compProd_apply_prod (measurableSet_singleton u)
      (measurable_box _ _),lintegral_singleton,ENNReal.toReal_mul,η,
      Measure.map_apply ma (measurableSet_singleton u),
      Measure.map_apply (ma.prodMk my) ((measurableSet_singleton u).prod (measurable_box _ _))] at H
    have H' : (κ u).real (box z R⁻¹) * μ.real (a ⁻¹' {u}) =
        μ.real ((a ⁻¹' {u}) ∩ (Y ⁻¹' box z R⁻¹)) := H
    apply (mul_le_mul_iff_left₀ (hw.trans_le (heavy u hu))).mp
    rw [H',mul_comm B]
    exact (boxes u hu z).trans (mul_le_mul_of_nonneg_right (heavy u hu) hB)
  · rw [if_neg hu]
    simp [bound,hB]

theorem light_mass {s : Finset ℝ} (hw : 0 < w)
    (support : ∀ᵐ x ∂μ, a x ∈ s) :
    ∃ L : Set ℝ, MeasurableSet L ∧ L ⊆ ↑s ∧
      (∀ u ∈ L, w ≤ μ.real (a ⁻¹' {u})) ∧
      μ.real (a ⁻¹' L)ᶜ ≤ (s.card:ℝ)*w := by
  classical
  let T := s.filter (fun u => μ.real (a ⁻¹' {u}) < w)
  let L : Set ℝ := ↑s \ ↑T
  have H (u : ℝ) (hu : u ∈ L) : w ≤ μ.real (a ⁻¹' {u}) :=
    not_lt.mp fun h => hu.2 (Finset.mem_filter.mpr ⟨hu.1,h⟩)
  refine ⟨L,((s.finite_toSet).subset sdiff_subset).measurableSet,sdiff_subset,H,?_⟩
  have sub : (a ⁻¹' L)ᶜ ≤ᵐ[μ] ⋃ u ∈ T, a ⁻¹' {u} := by
    filter_upwards [support] with x hx
    intro h
    have hT : a x ∈ T := by_contra fun ht => h ⟨hx,ht⟩
    exact mem_iUnion₂.mpr ⟨a x,hT,rfl⟩
  have hi := measureReal_biUnion_finset_le (μ:=μ) T (fun u => a ⁻¹' {u})
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)).trans
    (hi.trans ((Finset.sum_le_sum (g:=fun _ => w)
      (fun u hu => (Finset.mem_filter.mp hu).2.le)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Finset.card_le_card (Finset.filter_subset _ s))) hw.le


theorem rounded_kernel {s : Finset ℝ} (ma : Measurable a) (my : Measurable Y)
    (support : ∀ᵐ x ∂μ, a x ∈ s) (hw : 0 < w) (hB : 0 ≤ B)
    (boxes : ∀ u ∈ s, ∀ z, μ.real ((a ⁻¹' {u}) ∩ (Y ⁻¹' box z R⁻¹)) ≤ w * B) :
    ∃ D : Set ℝ, MeasurableSet D ∧ μ.real Dᶜ ≤ (s.card:ℝ)*w ∧
      ∃ κ : Kernel ℝ Plane, IsFiniteKernel κ ∧
      (μ.restrict D).map (fun x => (a x,Y x)) = (μ.restrict D).map a ⊗ₘ κ ∧
      ∀ u, bound (κ u) R B := by
  obtain ⟨L,ml,sub,heavy,small⟩ := light_mass hw support
  refine ⟨a ⁻¹' L,ma ml,small,atom_kernel ma my ml (ae_restrict_mem (ma ml)) hw hB ?_ ?_⟩
  · intro u hu
    have le : a ⁻¹' {u} ⊆ a ⁻¹' L := preimage_mono (singleton_subset_iff.mpr hu)
    rw [measureReal_restrict_apply (ma (measurableSet_singleton u)),inter_eq_self_of_subset_left le]
    exact heavy u hu
  · intro u hu z
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_le_self _)).trans
      (boxes u (sub hu) z)

theorem trimmed_mass {D G : Set ℝ} (md : MeasurableSet D) :
    μ.real G ≤ (μ.restrict D).real G + μ.real Dᶜ := by
  have H := Measure.restrict_add_restrict_compl (μ:=μ) md
  have h := congrArg (fun ν : Measure ℝ => ν G) H
  rw [Measure.add_apply] at h
  have hu : (μ.restrict Dᶜ).real G ≤ μ.real Dᶜ := by
    refine (measureReal_mono (subset_univ _)).trans_eq ?_
    rw [Measure.real_def,Measure.restrict_apply_univ,Measure.real_def]
  rw [Measure.real_def,← h,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact add_le_add le_rfl hu

end ComplexWeierstrass.Past
