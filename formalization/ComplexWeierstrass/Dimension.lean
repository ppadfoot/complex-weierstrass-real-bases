import ComplexWeierstrass.Branches

/-! Conditional exact dimensions for two blocks of arbitrary dimension.
All information here uses natural logarithms. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory ProbabilityTheory Set Filter Metric Takagi
open scoped ENNReal Topology ProbabilityTheory

variable {S X Y Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
  [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [HasBesicovitchCovering X] [MetricSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] [HasBesicovitchCovering Y]

def LocalRate {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) (z : Z) (a : ℝ) : Prop :=
  Tendsto (fun r : ℝ => Real.log (μ (ball z r)).toReal / Real.log r) (𝓝[>] 0) (𝓝 a)

variable (ν : Kernel S X) (ρ γ : Kernel (S × X) Y)
  [IsMarkovKernel ν] [IsFiniteKernel ρ] [IsMarkovKernel γ]

/-- Successor data for a labelled branch. The label is included in s but
the parent laws ν and γ at the next state must not depend on the next label.
The product step is an equality of finite measures before taking slices. -/
structure SplitDynamics (P : Measure Ω) (T : Ω → Ω)
    (m : Measure S) (s : Ω → S) (x : Ω → X) (y : Ω → Y) (q : ℝ) where
  d : S → S
  f : S → X → X
  i : S → X → X
  g : S → Y → Y
  md : Measurable d
  mf : ∀ a, Measurable (f a)
  mi : Measurable (Function.uncurry i)
  mg : Measurable (Function.uncurry g)
  inv : ∀ a, Function.LeftInverse (i a) (f a)
  distF : ∀ a u v, dist (f a u) (f a v) = q * dist u v
  distG : ∀ a u v, dist (g a u) (g a v) = q * dist u v
  step : ∀ᵐ a ∂m, ProductStep ν ρ γ d f g a
  orbit : ∀ᵐ p ∂P, f (s p) (x (T p)) = x p ∧ g (s p) (y (T p)) = y p ∧
    ν (d (s p)) = ν (s (T p)) ∧ γ (d (s p), x (T p)) = γ (s (T p), x (T p))

omit [HasBesicovitchCovering X] [HasBesicovitchCovering Y] [SecondCountableTopology X] [BorelSpace X] in
theorem split_similarity (m : Measure S) [IsFiniteMeasure m]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → Ω)
    (s : Ω → S) (x : Ω → X) (y : Ω → Y)
    (ms : Measurable s) (mx : Measurable x)
    (law : P.map (fun p => (s p,x p)) = m ⊗ₘ horizontal ν ρ)
    (bound : ∀ z, ρ z univ ≤ 1) {q : ℝ}
    (D : SplitDynamics ν ρ γ P T m s x y q) :
    SimilarityBranch (μ := P) T s x (horizontal ν ρ) ν q ∧
    SimilarityBranch (μ := P) T (fun p => (s p,x p)) y ρ γ q := by
  have ac : m ⊗ₘ horizontal ν ρ ≪ m ⊗ₘ ν :=
    Measure.AbsolutelyContinuous.compProd_right
      (Eventually.of_forall fun a => Measure.absolutelyContinuous_of_le (horizontal_le ν ρ bound a))
  have acs : P.map s ≪ m := by
    have r := ac.map measurable_fst
    rw [← law, Measure.map_map measurable_fst (ms.prodMk mx)] at r
    change P.map s ≪ (m ⊗ₘ ν).fst at r
    rwa [Measure.fst_compProd] at r
  have st := ae_of_ae_map ms.aemeasurable (acs.ae_le D.step)
  constructor
  · filter_upwards [st,D.orbit] with p ha hp
    refine ⟨D.f (s p),D.distF _,hp.1,?_⟩
    have gmeas : Measurable (D.g (s p)) := D.mg.comp measurable_prodMk_left
    rw [← hp.2.2.1]
    exact horizontal_step ν ρ γ _ (D.mf _) gmeas ha
  · have eq := vertical_step ν ρ γ m P s x ms mx law bound D.md D.mf D.mi D.mg D.inv D.step
    filter_upwards [eq,D.orbit] with p ha hp
    refine ⟨D.g (s p),D.distG _,hp.2.1,?_⟩
    have inv : D.i (s p) (x p) = x (T p) := by
      rw [← hp.1]
      exact D.inv _ _
    rw [inv, hp.2.2.2] at ha
    exact ha

omit [HasBesicovitchCovering Y] [MetricSpace Y] [SecondCountableTopology Y] [BorelSpace Y] in
theorem posterior_information (m : Measure S) [IsFiniteMeasure m] (P : Measure Ω)
    (s : Ω → S) (x : Ω → X) (ms : Measurable s) (mx : Measurable x)
    (law : P.map (fun p => (s p,x p)) = m ⊗ₘ horizontal ν ρ)
    (bound : ∀ z, ρ z univ ≤ 1) {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (h1 : q < 1) :
    limitingInfo (horizontal ν ρ) ν s x (fun n => R*q^n) =ᵐ[P]
      fun p => -Real.log (ρ (s p,x p) univ).toReal := by
  let r := fun n : ℕ => R*q^n
  have tiny : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).const_mul R,
      Eventually.of_forall (fun n => mul_pos hR (pow_pos hq n))⟩
  let F (z : S × X) := limitingInfo (horizontal ν ρ) ν Prod.fst Prod.snd r z
  let G (z : S × X) := -Real.log (ρ z univ).toReal
  have mf : Measurable F := Measurable.liminf (fun n =>
    measurable_branchBallInfo (horizontal ν ρ) ν (r n))
  have mg : Measurable G := (ρ.measurable_coe MeasurableSet.univ).ennreal_toReal.log.neg
  have E : F =ᵐ[P.map (fun p => (s p,x p))] G := by
    rw [law]
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun mf mg)
    apply Eventually.of_forall
    intro a
    filter_upwards [limitingInfo_eq_posterior (horizontal ν ρ) ν (horizontal_le ν ρ bound) tiny a,
      horizontal_posterior ν ρ bound a] with z h e
    rw [e] at h
    exact h
  exact ae_of_ae_map (ms.prodMk mx).aemeasurable E

/-- Dimension chain rule at a sampled point. Both rates are proved,
including the information correction when the observed coordinates do
not determine the full label. -/
theorem conditional_dimension_chain (m : Measure S) [IsFiniteMeasure m]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → Ω) (erg : Ergodic T P)
    (s : Ω → S) (x : Ω → X) (y : Ω → Y)
    (ms : Measurable s) (mx : Measurable x) (my : Measurable y)
    (law : P.map (fun p => ((s p,x p),y p)) = (m ⊗ₘ ν) ⊗ₘ ρ)
    (dom : ∀ z, ρ z ≤ γ z)
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (h1 : q < 1)
    (fullX : ∀ᵐ p ∂P, ν (s p) (closedBall (x p) R) = 1)
    (fullY : ∀ᵐ p ∂P, γ (s p,x p) (closedBall (y p) R) = 1)
    (D : SplitDynamics ν ρ γ P T m s x y q) :
    let prior := ∫ p, -Real.log (horizontal ν ρ (s p) univ).toReal ∂P
    let middle := ∫ p, -Real.log (ρ (s p,x p) univ).toReal ∂P
    let post := ∫ p, limitingInfo ρ γ (fun w => (s w,x w)) y (fun n => R*q^n) p ∂P
    ∀ᵐ p ∂P, LocalRate (ν (s p)) (x p) ((prior-middle)/(-Real.log q)) ∧
      LocalRate (γ (s p,x p)) (y p) ((middle-post)/(-Real.log q)) := by
  have bd : ∀ z, ρ z univ ≤ 1 := fun z => ((dom z) univ).trans prob_le_one
  have j := horizontal_sample ν ρ m P s x y ms mx my law
  obtain ⟨sx,sy⟩ := split_similarity ν ρ γ m P T s x y ms mx j bd D
  have ax := (stationary_similarity_dimension erg m (horizontal ν ρ) ν (horizontal_le ν ρ bd)
    s x ms mx j hR hq h1 fullX sx).2.2
  have ay := (stationary_similarity_dimension erg (m ⊗ₘ ν) ρ γ dom
    (fun p => (s p,x p)) y (ms.prodMk mx) my law hR hq h1 fullY sy).2.2
  have e := posterior_information ν ρ m P s x ms mx j bd hR hq h1
  rw [integral_congr_ae e] at ax
  exact ax.and ay



/-- If the digit is determined by the two observed blocks, the posterior
information is zero. The restricting set need not vary measurably in a.
Only the two kernels have to be measurable. -/
theorem restrict_information_zero {A Z : Type*} [MeasurableSpace A] [MetricSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [HasBesicovitchCovering Z]
    (m : Measure A) [IsFiniteMeasure m] (P : Measure Ω)
    (κ K : Kernel A Z) [IsFiniteKernel κ] [IsMarkovKernel K]
    (s : Ω → A) (z : Ω → Z) (ms : Measurable s) (mz : Measurable z)
    (law : P.map (fun p => (s p,z p)) = m ⊗ₘ κ)
    (restr : ∀ a, ∃ U, MeasurableSet U ∧ κ a = (K a).restrict U)
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (h1 : q < 1) :
    (∫ p, limitingInfo κ K s z (fun n => R*q^n) p ∂P) = 0 := by
  let r := fun n : ℕ => R*q^n
  have tiny : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).const_mul R,
      Eventually.of_forall (fun n => mul_pos hR (pow_pos hq n))⟩
  let F (u : A × Z) := limitingInfo κ K Prod.fst Prod.snd r u
  have mf : Measurable F := Measurable.liminf (fun n => measurable_branchBallInfo κ K (r n))
  have dom : ∀ a, κ a ≤ K a := by
    intro a
    obtain ⟨_,_,e⟩ := restr a
    rw [e]; exact Measure.restrict_le_self
  have e : ∀ᵐ u ∂P.map (fun p => (s p,z p)), F u = 0 := by
    rw [law]
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun mf measurable_const)
    apply Eventually.of_forall
    intro a
    obtain ⟨U,hU,H⟩ := restr a
    have rone : ∀ᵐ u ∂κ a, (κ a).rnDeriv (K a) u = 1 := by
      rw [H]
      filter_upwards [ae_restrict_mem hU,ae_restrict_of_ae ((K a).rnDeriv_restrict_self hU)] with u hu he
      simp only [he,indicator_of_mem hu, Pi.one_apply]
    filter_upwards [limitingInfo_eq_posterior κ K dom tiny a,rone] with u hu hh
    simp only [hh, ENNReal.toReal_one, Real.log_one,neg_zero] at hu
    exact hu
  exact integral_eq_zero_of_ae (ae_of_ae_map (ms.prodMk mz).aemeasurable e)

/-- With a visible digit the two limiting dimensions sum to the mean
information of the branch divided by the contraction exponent. -/
theorem conditional_dimension_sum (m : Measure S) [IsFiniteMeasure m]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → Ω) (erg : Ergodic T P)
    (s : Ω → S) (x : Ω → X) (y : Ω → Y)
    (ms : Measurable s) (mx : Measurable x) (my : Measurable y)
    (law : P.map (fun p => ((s p,x p),y p)) = (m ⊗ₘ ν) ⊗ₘ ρ)
    (restr : ∀ a, ∃ U, MeasurableSet U ∧ ρ a = (γ a).restrict U)
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (h1 : q < 1)
    (fullX : ∀ᵐ p ∂P, ν (s p) (closedBall (x p) R) = 1)
    (fullY : ∀ᵐ p ∂P, γ (s p,x p) (closedBall (y p) R) = 1)
    (D : SplitDynamics ν ρ γ P T m s x y q) :
    ∃ h v : ℝ,
      h + v = (∫ p, -Real.log (horizontal ν ρ (s p) univ).toReal ∂P) / (-Real.log q) ∧
      ∀ᵐ p ∂P, LocalRate (ν (s p)) (x p) h ∧ LocalRate (γ (s p,x p)) (y p) v := by
  have dom : ∀ a, ρ a ≤ γ a := by
    intro a
    obtain ⟨_,_,e⟩ := restr a
    rw [e]; exact Measure.restrict_le_self
  have h := conditional_dimension_chain ν ρ γ m P T erg s x y ms mx my law dom hR hq h1 fullX fullY D
  have post := restrict_information_zero (m ⊗ₘ ν) P ρ γ (fun p => (s p,x p)) y
    (ms.prodMk mx) my law restr hR hq h1
  dsimp only at h
  rw [post,sub_zero] at h
  refine ⟨_,_,?_,h⟩
  rw [← add_div, sub_add_cancel]

end ComplexWeierstrass
