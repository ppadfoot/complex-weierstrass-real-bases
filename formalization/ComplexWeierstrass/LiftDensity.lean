import ComplexWeierstrass.StripMeasures
import Mathlib.Probability.Kernel.RadonNikodym

/-! A dominated law on the output space is lifted to a density on the
original input. Truncating this density and restricting the input at the
same time gives increasing measurable subkernels. -/
noncomputable section
namespace ComplexWeierstrass.Fibres
open Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric
open scoped ENNReal ProbabilityTheory Topology

variable {X : Type*} [MeasurableSpace X] (μ : Measure ℝ) [IsFiniteMeasure μ]
  {Z : X → ℝ → Plane} (hZ : Measurable (Function.uncurry Z))

def source (hZ : Measurable (Function.uncurry Z)) : Kernel X Plane where
  toFun x := μ.map (Z x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.map_apply (hZ.of_uncurry_left) hA]
    exact measurable_measure_prodMk_left (ν := μ) (hZ hA)

theorem source_apply (x : X) : source μ hZ x = μ.map (Z x) := rfl

instance : IsFiniteKernel (source μ hZ) := by
  refine ⟨μ univ,measure_lt_top _ _,fun x => ?_⟩
  rw [source_apply,Measure.map_apply hZ.of_uncurry_left MeasurableSet.univ,preimage_univ]

def weighted (hZ : Measurable (Function.uncurry Z))
    (w : X × ℝ → ℝ≥0∞) (hw : Measurable w) : Kernel X Plane where
  toFun x := (μ.withDensity fun u => w (x,u)).map (Z x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.map_apply hZ.of_uncurry_left hA,withDensity_apply _ (hZ.of_uncurry_left hA),
      ← lintegral_indicator (hZ.of_uncurry_left hA)]
    have m : Measurable ((Function.uncurry Z ⁻¹' A).indicator w) := hw.indicator (hZ hA)
    have h := Measurable.lintegral_prod_right (ν := μ)
      (f := fun x u => (Function.uncurry Z ⁻¹' A).indicator w (x,u)) m
    exact h

theorem weighted_apply (w : X × ℝ → ℝ≥0∞) (hw : Measurable w)
    (x : X) {A : Set Plane} (hA : MeasurableSet A) :
    weighted μ hZ w hw x A = ∫⁻ u in Z x ⁻¹' A, w (x,u) ∂μ := by
  change ((μ.withDensity fun u => w (x,u)).map (Z x)) A = _
  rw [Measure.map_apply hZ.of_uncurry_left hA,withDensity_apply _ (hZ.of_uncurry_left hA)]

variable (κ : Kernel X Plane) [IsFiniteKernel κ]

theorem lift_density (hZ : Measurable (Function.uncurry Z))
    (D : ℕ → Set (X × ℝ)) (mD : ∀ j, MeasurableSet (D j)) (mono : Monotone D) :
    ∃ ν : ℕ → Kernel X Plane,
      (∀ j x, ν j x ≤ κ x) ∧ (∀ x, Monotone fun j => ν j x) ∧
      (∀ j x A, MeasurableSet A →
        ν j x A ≤ (j:ℝ≥0∞)*μ (Z x ⁻¹' A ∩ {u | (x,u) ∈ D j})) ∧
      ∀ x, κ x ≪ μ.map (Z x) → (∀ᵐ u ∂μ, ∃ j, (x,u) ∈ D j) →
        ∀ A, MeasurableSet A → (⨆ j, ν j x A) = κ x A := by
  let η := source μ hZ
  let w (p : X × ℝ) := κ.rnDeriv η p.1 (Z p.1 p.2)
  have mw : Measurable w := (κ.measurable_rnDeriv η).comp (measurable_fst.prodMk hZ)
  let f (j : ℕ) := (D j).indicator (fun p => min (j:ℝ≥0∞) (w p))
  have mf (j : ℕ) : Measurable (f j) := (measurable_const.min mw).indicator (mD j)
  have le (j : ℕ) (p : X × ℝ) : f j p ≤ w p := by
    by_cases h : p ∈ D j
    · simp [f,h]
    · simp [f,h]
  have inc : Monotone f := by
    intro i j hij p
    by_cases h : p ∈ D i
    · simp only [f,indicator_of_mem h,indicator_of_mem (mono hij h)]
      exact min_le_min (Nat.cast_le.mpr hij) le_rfl
    · simp [f,h]
  refine ⟨fun j => weighted μ hZ (f j) (mf j),?_,?_,?_,?_⟩
  · intro j x
    apply Measure.le_intro
    intro A hA _
    rw [weighted_apply μ hZ _ _ _ hA]
    have h := (Kernel.setLIntegral_rnDeriv_le (κ:=κ) (η:=η) (a:=x) hA)
    unfold η at h
    rw [source_apply,setLIntegral_map hA (Kernel.measurable_rnDeriv_right _ _ _) hZ.of_uncurry_left] at h
    exact (lintegral_mono fun u => le j (x,u)).trans h
  · intro x i j hij
    apply Measure.le_intro
    intro A hA _
    rw [weighted_apply μ hZ _ _ _ hA,weighted_apply μ hZ _ _ _ hA]
    exact lintegral_mono fun u => inc hij (x,u)
  · intro j x A hA
    rw [weighted_apply μ hZ _ _ _ hA]
    have ms : MeasurableSet {u | (x,u) ∈ D j} := measurable_prodMk_left (mD j)
    have b : ∀ u, f j (x,u) ≤ {u | (x,u) ∈ D j}.indicator (fun _ => (j:ℝ≥0∞)) u := by
      intro u
      by_cases h : (x,u) ∈ D j <;> simp [f,h]
    refine (lintegral_mono b).trans_eq ?_
    rw [lintegral_indicator ms,setLIntegral_const,Measure.restrict_apply ms,inter_comm]
  · intro x hac hfull A hA
    have e := Kernel.setLIntegral_rnDeriv (κ:=κ) (η:=η) (a:=x) hac hA
    unfold η at e
    rw [source_apply,setLIntegral_map hA (Kernel.measurable_rnDeriv_right _ _ _) hZ.of_uncurry_left] at e
    simp only [weighted_apply μ hZ _ _ _ hA]
    rw [← lintegral_iSup (f := fun j u => f j (x,u))
      (fun j => (mf j).comp measurable_prodMk_left) (fun _ _ hij u => inc hij (x,u)),← e]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hfull] with u hu
    change (⨆ j, f j (x,u)) = w (x,u)
    refine le_antisymm (iSup_le fun j => le j _) ?_
    by_contra! h
    obtain ⟨j,hj⟩ := hu
    obtain ⟨n,hn⟩ := exists_lt_of_lt_ciSup (show (⨆ j, f j (x,u)) < ⨆ n : ℕ, (n:ℝ≥0∞) by
      rw [ENNReal.iSup_natCast];exact h.trans_le le_top)
    have hn' := hn.trans_le (Nat.cast_le.mpr (le_max_right j n))
    have bad := le_iSup (fun i => f i (x,u)) (max j n)
    rw [show f (max j n) (x,u) = _ from indicator_of_mem (mono (le_max_left j n) hj) _] at bad
    exact (not_lt.mpr bad) (lt_min hn' h)

end ComplexWeierstrass.Fibres
