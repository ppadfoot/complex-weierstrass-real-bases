import Takagi.SimilarityEntropy
import Mathlib.Probability.Kernel.CompProdEqIff

/-! Disintegration of one step of a marked similarity process.

The variable a includes the digit of the branch. ν is the unlabelled
horizontal law. ρ contains the vertical mass retained on that branch,
before normalisation. No density or smoothness of either marginal is required.
-/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory ProbabilityTheory Set Filter Metric Takagi
open scoped ENNReal Topology ProbabilityTheory

variable {S X Y Ω : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω]

/-- Marginal of a branch on two blocks. -/
def horizontal (ν : Kernel S X) (ρ : Kernel (S × X) Y) := (ν ⊗ₖ ρ).fst

instance (ν : Kernel S X) (ρ : Kernel (S × X) Y) [IsMarkovKernel ν] [IsFiniteKernel ρ] :
    IsFiniteKernel (horizontal ν ρ) := by unfold horizontal; infer_instance

variable (ν : Kernel S X) (ρ : Kernel (S × X) Y) [IsMarkovKernel ν] [IsFiniteKernel ρ]

theorem horizontal_density (a : S) :
    horizontal ν ρ a = (ν a).withDensity (fun x => ρ (a,x) univ) := by
  ext U hU
  rw [horizontal, Kernel.fst_compProd_apply ν ρ a hU, withDensity_apply _ hU,
      lintegral_indicator hU]

theorem horizontal_le (bound : ∀ z, ρ z univ ≤ 1) (a : S) :
    horizontal ν ρ a ≤ ν a := by
  rw [horizontal_density]
  have h : (fun x => ρ (a,x) univ) ≤ᵐ[ν a] (fun _ => (1 : ℝ≥0∞)) :=
    Eventually.of_forall fun x => bound _
  exact (withDensity_mono h).trans_eq (by simp)

theorem horizontal_sample (m : Measure S) [IsFiniteMeasure m] (P : Measure Ω)
    (s : Ω → S) (x : Ω → X) (y : Ω → Y)
    (ms : Measurable s) (mx : Measurable x) (my : Measurable y)
    (law : P.map (fun p => ((s p,x p),y p)) = (m ⊗ₘ ν) ⊗ₘ ρ) :
    P.map (fun p => (s p,x p)) = m ⊗ₘ horizontal ν ρ := by
  have h := congrArg (Measure.map Prod.fst) law
  rw [Measure.map_map measurable_fst ((ms.prodMk mx).prodMk my)] at h
  refine h.trans ?_
  ext A hA
  rw [Measure.map_apply measurable_fst hA, ← Measure.compProd_assoc, Measure.map_apply
    MeasurableEquiv.prodAssoc.symm.measurable (measurable_fst hA),
    Measure.compProd_apply (MeasurableEquiv.prodAssoc.symm.measurable (measurable_fst hA)),
    Measure.compProd_apply hA]
  apply lintegral_congr
  intro a
  rw [horizontal, Kernel.fst_apply' _ _ (measurable_prodMk_left hA)]
  rfl

/-- The probability of the digit after observing the horizontal coordinate is
the mass of the remaining vertical branch. -/
theorem horizontal_posterior (bound : ∀ z, ρ z univ ≤ 1) (a : S) :
    ∀ᵐ x ∂horizontal ν ρ a, (horizontal ν ρ a).rnDeriv (ν a) x = ρ (a,x) univ := by
  have h : Measurable (fun x => ρ (a,x) univ) :=
    (ρ.measurable_coe MeasurableSet.univ).comp measurable_prodMk_left
  apply (Measure.absolutelyContinuous_of_le (horizontal_le ν ρ bound a)).ae_le
  rw [horizontal_density]
  exact Measure.rnDeriv_withDensity (ν a) h

/-- Pull a child kernel back to the original horizontal coordinate and
restore the conditional weight of the digit. -/
def returned (γ : Kernel (S × X) Y) [IsMarkovKernel γ]
    {d : S → S} {i : S → X → X} {g : S → Y → Y}
    (md : Measurable d) (mi : Measurable (Function.uncurry i))
    (mg : Measurable (Function.uncurry g)) : Kernel (S × X) Y where
  toFun z := (ρ z univ) • (γ (d z.1, i z.1 z.2)).map (g z.1)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    let l := fun z : S × X => (d z.1,i z.1 z.2)
    have ml : Measurable l := (md.comp measurable_fst).prodMk mi
    let G := fun z : (S × X) × Y => g z.1.1 z.2
    have mG : Measurable G := mg.comp (measurable_fst.fst.prodMk measurable_snd)
    have mga (a : S) : Measurable (g a) := mg.comp measurable_prodMk_left
    simp only [Measure.smul_apply, Measure.map_apply (mga _) hB, smul_eq_mul]
    exact (ρ.measurable_coe MeasurableSet.univ).mul
      (Kernel.measurable_kernel_prodMk_left (κ := γ.comap l ml) (mG hB))

instance returned_finite (γ : Kernel (S × X) Y) [IsMarkovKernel γ]
    {d : S → S} {i : S → X → X} {g : S → Y → Y}
    (md : Measurable d) (mi : Measurable (Function.uncurry i))
    (mg : Measurable (Function.uncurry g)) : IsFiniteKernel (returned ρ γ md mi mg) := by
  obtain ⟨C,hC,bd⟩ := IsFiniteKernel.exists_univ_le (κ := ρ)
  refine ⟨⟨C,hC,fun z => ?_⟩⟩
  have m : Measurable (g z.1) := mg.comp measurable_prodMk_left
  change (ρ z univ) * ((γ (d z.1, i z.1 z.2)).map (g z.1) univ) ≤ C
  rw [Measure.map_apply m MeasurableSet.univ, preimage_univ, measure_univ (μ := γ (d z.1, i z.1 z.2)), mul_one]
  exact bd z



variable (γ : Kernel (S × X) Y) [IsMarkovKernel γ]
  {d : S → S} {i f : S → X → X} {g : S → Y → Y}

/-- One product branch is a scaled pushforward of the entire child law.
The scalar factor is allowed to be zero. -/
def ProductStep (d : S → S) (f : S → X → X) (g : S → Y → Y) (a : S) : Prop :=
  (ν ⊗ₖ ρ) a = horizontal ν ρ a univ •
    ((ν ⊗ₖ γ) (d a)).map (Prod.map (f a) (g a))

omit [IsFiniteKernel ρ] in
theorem horizontal_step (a : S) (mf : Measurable (f a)) (mg : Measurable (g a))
    (h : ProductStep ν ρ γ d f g a) :
    horizontal ν ρ a = horizontal ν ρ a univ • (ν (d a)).map (f a) := by
  have H := congrArg (Measure.map Prod.fst) h
  rw [Measure.map_smul, Measure.map_map measurable_fst (mf.prodMap mg)] at H
  refine (Kernel.fst_apply _ _).trans (H.trans ?_)
  have hf : ((ν ⊗ₖ γ) (d a)).map Prod.fst = ν (d a) := by
    rw [← Kernel.fst_apply,Kernel.fst_compProd]
  rw [← hf, Measure.map_map mf measurable_fst]
  rfl

theorem return_one (md : Measurable d) (mi : Measurable (Function.uncurry i))
    (mg : Measurable (Function.uncurry g)) (a : S) (mf : Measurable (f a))
    (inv : Function.LeftInverse (i a) (f a))
    (h : ProductStep ν ρ γ d f g a) :
    (ν ⊗ₖ ρ) a = (ν ⊗ₖ returned ρ γ md mi mg) a := by
  have mga : Measurable (g a) := mg.comp measurable_prodMk_left
  have mia : Measurable (i a) := mi.comp measurable_prodMk_left
  have hd := horizontal_step ν ρ γ a mf mga h
  let L := ((γ.sectR (d a)).comap (i a) mia).map (g a)
  have ml (x : X) : L x = (γ (d a, i a x)).map (g a) := by
    simp only [L,Kernel.map_apply _ mga,Kernel.comap_apply,Kernel.sectR_apply]
  have dd : (ν ⊗ₖ returned ρ γ md mi mg) a = horizontal ν ρ a ⊗ₘ L := by
    rw [Kernel.compProd_apply_eq_compProd_sectR, horizontal_density]
    ext U hU
    rw [Measure.compProd_apply hU, Measure.compProd_apply hU,
      lintegral_withDensity_eq_lintegral_mul (ν a) (f := fun x => ρ (a,x) univ)
        ((ρ.measurable_coe MeasurableSet.univ).comp measurable_prodMk_left)
        (Kernel.measurable_kernel_prodMk_left (κ := L) hU)]
    apply lintegral_congr
    intro x
    rw [Pi.mul_apply, ml]
    rfl
  rw [dd, hd, Measure.compProd_smul_left]
  refine Eq.trans h ?_
  congr 1
  rw [Kernel.compProd_apply_eq_compProd_sectR]
  ext U hU
  rw [Measure.map_apply (mf.prodMap mga) hU, Measure.compProd_apply ((mf.prodMap mga) hU),
    Measure.compProd_apply hU, lintegral_map (Kernel.measurable_kernel_prodMk_left hU) mf]
  apply lintegral_congr
  intro x
  rw [ml, inv x, Measure.map_apply mga (measurable_prodMk_left hU)]
  rfl



/-- The slice identity holds in the original probability space. No version
of an individual conditional measure needs to be selected by hand. -/
theorem vertical_step [MeasurableSpace.CountableOrCountablyGenerated (S × X) Y]
    (m : Measure S) [IsFiniteMeasure m] (P : Measure Ω)
    (s : Ω → S) (x : Ω → X) (ms : Measurable s) (mx : Measurable x)
    (law : P.map (fun p => (s p,x p)) = m ⊗ₘ horizontal ν ρ)
    (bound : ∀ z, ρ z univ ≤ 1) (md : Measurable d)
    (mf : ∀ a, Measurable (f a)) (mi : Measurable (Function.uncurry i))
    (mg : Measurable (Function.uncurry g)) (inv : ∀ a, Function.LeftInverse (i a) (f a))
    (h : ∀ᵐ a ∂m, ProductStep ν ρ γ d f g a) :
    ∀ᵐ p ∂P, ρ (s p,x p) = (ρ (s p,x p) univ) •
      (γ (d (s p), i (s p) (x p))).map (g (s p)) := by
  let L := returned ρ γ md mi mg
  have eq : (m ⊗ₘ ν) ⊗ₘ ρ = (m ⊗ₘ ν) ⊗ₘ L := by
    rw [← Measure.compProd_assoc, ← Measure.compProd_assoc (η := L)]
    exact congrArg (Measure.map MeasurableEquiv.prodAssoc.symm)
      (Measure.compProd_congr (h.mono fun a ha =>
        return_one ν ρ γ md mi mg a (mf a) (inv a) ha))
  have ac : m ⊗ₘ horizontal ν ρ ≪ m ⊗ₘ ν :=
    Measure.AbsolutelyContinuous.compProd_right
      (Eventually.of_forall fun a => Measure.absolutelyContinuous_of_le (horizontal_le ν ρ bound a))
  have e : (ρ : S × X → Measure Y) =ᵐ[P.map (fun p => (s p,x p))] L := by
    rw [law]; exact ac.ae_le (Kernel.ae_eq_of_compProd_eq eq)
  exact ae_of_ae_map (ms.prodMk mx).aemeasurable e

end ComplexWeierstrass
