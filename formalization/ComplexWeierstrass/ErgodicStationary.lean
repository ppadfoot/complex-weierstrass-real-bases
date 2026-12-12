import ComplexWeierstrass.StationaryTransfer
import ComplexWeierstrass.Components

/-! Reduction to ergodic, translation-invariant phase laws. The event
of having a given lower dimension is measurable via the time restrictions. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Set Metric Filter MeasureTheory ProbabilityTheory Fibres
open scoped ENNReal Topology ProbabilityTheory

theorem measurable_lower (b l d : ℝ) :
    MeasurableSet {V | SmallBalls (imageLaw b l V (Icc 0 1)) d} := by
  let Z := planar b l
  have m : Measurable (Function.uncurry Z) := measurable_family b l measurable_id
  let G (q : ℚ) := ⋃ j, ballSet Z (q:ℝ) j
  let T (q : ℚ) := {V | length (Prod.mk V ⁻¹' (G q)ᶜ) = 0}
  have mG (q : ℚ) : MeasurableSet (G q) :=
    MeasurableSet.iUnion fun j => measurable_ballSet m _ j
  have mT (q : ℚ) : MeasurableSet (T q) :=
    measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=length) (mG q).compl) measurable_const
  have eq : {V | SmallBalls (imageLaw b l V (Icc 0 1)) d} =
      ⋂ q : ℚ, ⋂ (_ : 0 ≤ (q:ℝ)), ⋂ (_ : (q:ℝ) < d), T q := by
    ext V
    simp only [mem_ofPred,mem_iInter]
    constructor
    · intro h q hq hqd
      have H : ∀ᵐ u ∂length, (V,u) ∈ G q :=
        (ballSet_full m hq (d:=d) V (Or.inr ⟨hqd,h⟩)).mono fun _ hu => mem_iUnion.mpr hu
      exact ae_iff.mp H
    · intro h s hs hs'
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hs'
      have hq₀ := hs.trans hq.le
      let D (j : ℕ) := {u | (V,u) ∈ ballSet Z q j}
      let ν (j : ℕ) := (length.restrict (D j)).map (Z V)
      have full : ∀ᵐ u ∂length, (V,u) ∈ G q := ae_iff.mpr (h q hq₀ hq')
      have full' : ∀ᵐ u ∂length, u ∈ ⋃ j, D j := full.mono fun _ hu => by
        obtain ⟨j,hj⟩ := mem_iUnion.mp hu
        exact mem_iUnion.mpr ⟨j,hj⟩
      have dom : length ≤ Measure.sum (fun j => length.restrict (D j)) :=
        (Measure.restrict_eq_self_of_ae_mem full').symm.le.trans Measure.restrict_iUnion_le
      have H := Measure.map_mono dom (m.of_uncurry_left (x:=V))
      rw [Measure.map_sum m.of_uncurry_left.aemeasurable] at H
      refine restrictions (μ:=length.map (Z V)) (ν:=ν) hq (cost q) (cost_pos _)
        (fun _ => Measure.map_mono Measure.restrict_le_self m.of_uncurry_left) ?_ H
      intro j y δ hδ hδ'
      unfold ν
      rw [Measure.map_apply m.of_uncurry_left measurableSet_ball,
        Measure.restrict_apply (m.of_uncurry_left measurableSet_ball)]
      exact ballSet_bound m hq₀ V j y δ hδ hδ'
  rw [eq]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => mT q

def ErgodicHeight (b l d : ℝ) : Prop :=
  ∀ (P : Measure PhaseTorus) [IsProbabilityMeasure P], Ergodic phaseShift P →
    (∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) →
    ∀ᵐ V ∂P, SmallBalls (imageLaw b l V (Icc 0 1)) d

theorem of_ergodic {b l d : ℝ} (hb : 1 < b) (H : ErgodicHeight b l d) :
    StationaryHeight b l d := by
  let _ : MetricSpace PhaseTorus := TopologicalSpace.metrizableSpaceMetric PhaseTorus
  intro P hP
  let μ : Measure PhaseTorus := P
  obtain ⟨κ,hκ,average,erg,_⟩ :=
    Takagi.exists_ergodic_decomposition phaseShift.continuous.measurable hP.1
  have tr := stationary_decomposition_invariance μ κ hb
    (by rw [average];exact hP.2) (erg.mono fun _ he => he.toMeasurePreserving)
  rw [← average]
  apply Measure.ae_comp_of_ae_ae (measurable_lower b l d)
  filter_upwards [erg,tr] with ω hω htr
  exact H _ hω htr

def AlgebraicErgodicInput : Prop :=
  ∀ b α : ℝ, 1 < b → IsAlgebraic ℤ b → 0 < α → α < 1 →
    ErgodicHeight b (b^(-α)) (min 2 (1/α))

theorem main_of_ergodic (H : AlgebraicErgodicInput) : TheoremA ∧ TheoremB :=
  main_of_stationary fun b α hb hba ha ha1 => of_ergodic hb (H b α hb hba ha ha1)

end ComplexWeierstrass.Transfer
