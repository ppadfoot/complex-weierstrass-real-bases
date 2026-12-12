import ComplexWeierstrass.Dimension

/-! Simultaneous local dimensions of both blocks and their joint law. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory ProbabilityTheory Set Filter Metric Takagi
open scoped ENNReal Topology ProbabilityTheory

variable {S X Y Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
  [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [HasBesicovitchCovering X] [MetricSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] [HasBesicovitchCovering Y]
  [HasBesicovitchCovering (X × Y)]
  (ν : Kernel S X) (ρ γ : Kernel (S × X) Y)
  [IsMarkovKernel ν] [IsFiniteKernel ρ] [IsMarkovKernel γ]

/-- A measurable cell is visible from the pair. The horizontal and vertical
rates add to the joint rate. The label is allowed to be invisible from X alone. -/
theorem joint_dimension (m : Measure S) [IsFiniteMeasure m]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → Ω) (erg : Ergodic T P)
    (s : Ω → S) (x : Ω → X) (y : Ω → Y)
    (ms : Measurable s) (mx : Measurable x) (my : Measurable y)
    (law : P.map (fun p => ((s p,x p),y p)) = (m ⊗ₘ ν) ⊗ₘ ρ)
    (cell : ∀ a, ∃ U : Set (X × Y), MeasurableSet U ∧
        ∀ z, ρ (a,z) = (γ (a,z)).restrict (Prod.mk z ⁻¹' U))
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (h1 : q < 1)
    (fullX : ∀ᵐ p ∂P, ν (s p) (closedBall (x p) R) = 1)
    (fullY : ∀ᵐ p ∂P, γ (s p,x p) (closedBall (y p) R) = 1)
    (fullXY : ∀ᵐ p ∂P, (ν ⊗ₖ γ) (s p) (closedBall (x p,y p) R) = 1)
    (D : SplitDynamics ν ρ γ P T m s x y q)
    (next : ∀ᵐ p ∂P, (ν ⊗ₖ γ) (D.d (s p)) = (ν ⊗ₖ γ) (s (T p))) :
    ∃ h v : ℝ,
      h + v = (∫ p, -Real.log (horizontal ν ρ (s p) univ).toReal ∂P) / (-Real.log q) ∧
      ∀ᵐ p ∂P, LocalRate (ν (s p)) (x p) h ∧ LocalRate (γ (s p,x p)) (y p) v ∧
        LocalRate ((ν ⊗ₖ γ) (s p)) (x p,y p) (h+v) := by
  have slice : ∀ a, ∃ U, MeasurableSet U ∧ ρ a = (γ a).restrict U := by
    rintro ⟨a,z⟩
    obtain ⟨U,hU,H⟩ := cell a
    exact ⟨_,measurable_prodMk_left hU,H z⟩
  have restrict : ∀ a, ∃ U, MeasurableSet U ∧ (ν ⊗ₖ ρ) a = ((ν ⊗ₖ γ) a).restrict U := by
    intro a
    obtain ⟨U,hU,H⟩ := cell a
    refine ⟨U,hU,?_⟩
    ext A hA
    rw [Kernel.compProd_apply hA, Measure.restrict_apply hA,
        Kernel.compProd_apply (hA.inter hU)]
    apply lintegral_congr
    intro z
    rw [H,Measure.restrict_apply (measurable_prodMk_left hA)]
    rfl
  have dom : ∀ a, (ν ⊗ₖ ρ) a ≤ (ν ⊗ₖ γ) a := by
    intro a
    obtain ⟨U,_,e⟩ := restrict a
    rw [e]; exact Measure.restrict_le_self
  have joint : P.map (fun p => (s p,(x p,y p))) = m ⊗ₘ (ν ⊗ₖ ρ) := by
    have e := congrArg (Measure.map MeasurableEquiv.prodAssoc) law
    rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable ((ms.prodMk mx).prodMk my),
      Measure.compProd_assoc'] at e
    exact e
  have mass (a : S) : horizontal ν ρ a univ = (ν ⊗ₖ ρ) a univ := by
    rw [horizontal,Kernel.fst_apply' _ _ MeasurableSet.univ]
    rfl
  have support : P.map s ≪ m := by
    have ac : m ⊗ₘ (ν ⊗ₖ ρ) ≪ m ⊗ₘ (ν ⊗ₖ γ) :=
      Measure.AbsolutelyContinuous.compProd_right
        (Eventually.of_forall fun a => Measure.absolutelyContinuous_of_le (dom a))
    have r := ac.map measurable_fst
    rw [← joint,Measure.map_map measurable_fst (ms.prodMk (mx.prodMk my))] at r
    change P.map s ≪ (m ⊗ₘ (ν ⊗ₖ γ)).fst at r
    rwa [Measure.fst_compProd] at r
  have step : SimilarityBranch (μ := P) T s (fun p => (x p,y p)) (ν ⊗ₖ ρ) (ν ⊗ₖ γ) q := by
    filter_upwards [ae_of_ae_map ms.aemeasurable (support.ae_le D.step),D.orbit,next]
      with p e u w
    refine ⟨Prod.map (D.f (s p)) (D.g (s p)),?_,Prod.ext u.1 u.2.1,?_⟩
    · intro a b
      rw [Prod.dist_eq,Prod.dist_eq,mul_max_of_nonneg _ _ hq.le]
      exact congrArg₂ max (D.distF _ _ _) (D.distG _ _ _)
    · unfold ProductStep at e
      rwa [mass,w] at e
  have rate := (stationary_similarity_dimension erg m _ _ dom s _
    ms (mx.prodMk my) joint hR hq h1 fullXY step).2.2
  have post := restrict_information_zero m P _ _ s _ ms (mx.prodMk my) joint restrict hR hq h1
  dsimp only at rate
  rw [post,sub_zero] at rate
  obtain ⟨h,v,he,rates⟩ := conditional_dimension_sum ν ρ γ m P T erg s x y ms mx my
    law slice hR hq h1 fullX fullY D
  refine ⟨h,v,he,?_⟩
  filter_upwards [rates,rate] with p hp hp'
  refine ⟨hp.1,hp.2,?_⟩
  rw [he]; simp_rw [mass]
  exact hp'

end ComplexWeierstrass
