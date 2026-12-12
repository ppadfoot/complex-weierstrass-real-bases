import ComplexWeierstrass.Projection

/-! Specifications for both main theorems, and an exact list of the remaining
small-ball estimates for A. All unproved goals below are definitions of
propositions. Their use in theorems is always through explicit hypotheses. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

def TheoremA : Prop :=
  ∀ (b a : ℝ), 1 < b → 0 < a → ∀ (θ : ℕ → ℝ) (E : Set ℝ),
    Bornology.IsBounded E → NullMeasurableSet E volume → volume E ≠ 0 →
    (a ≤ 1 → ∀ (g : ℝ → ℂ), LocallyLipschitz g →
      Dimensions (curve b a θ + g) E (min 2 (1/a)) ∧
      Dimensions (track (curve b a θ + g)) E (min (3-2*a) (1/a))) ∧
    (1 < a → Dimensions (curve b a θ) E 1 ∧ Dimensions (track (curve b a θ)) E 1)

def firstWave (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
def plusCurve (b a : ℝ) := curve b a 0 - firstWave

def TheoremB : Prop :=
  ∀ (b a : ℝ), 1 < b → 0 < a → a < 1/2 →
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧
      dimH E = ENNReal.ofReal (1-a) ∧ BoxDimension E (1-a) ∧
      dimH (plusCurve b a '' E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (plusCurve b a '' E) (2-2*a) ∧
      dimH (spaceGraph (plusCurve b a) E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (spaceGraph (plusCurve b a) E) (2-2*a)

theorem plusCurve_eq_tsum {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (x : ℝ) :
    plusCurve b a x = ∑' n : ℕ, summand b a 0 (n+1) x := by
  have sm := (hasSum_curve hb ha 0 x).summable
  rw [plusCurve,Pi.sub_apply,curve_eq_tsum hb ha,← sm.sum_add_tsum_nat_add 1]
  simp [summand, firstWave]

theorem firstWave_bound : LipschitzWith (⟨4*Real.pi,by positivity⟩ : ℝ≥0) firstWave := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,Real.dist_eq]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [firstWave,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  apply (add_le_add (Real.abs_cos_sub_cos_le _ _) (Real.abs_sin_sub_sin_le _ _)).trans
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  change _ ≤ 4*Real.pi*|x-y|
  exact le_of_eq (by ring)

theorem firstWave_lipschitz : LocallyLipschitz firstWave := firstWave_bound.locallyLipschitz

def IntervalInput {X : Type*} [MetricSpace X] [MeasurableSpace X] (F : ℝ → X) (s : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → SmallBalls (observed F (Icc (-R) R)) s

def RoughGraphInput : Prop :=
  ∀ b a : ℝ, 1 < b → 0 < a → a < 1 → ∀ θ : ℕ → ℝ,
    IntervalInput (track (curve b a θ)) (min (3-2*a) (1/a))

def CriticalImageInput : Prop :=
  ∀ b : ℝ, 1 < b → ∀ (θ : ℕ → ℝ) (g : ℝ → ℂ), LocallyLipschitz g →
    IntervalInput (curve b 1 θ + g) 1

def SmoothImageInput : Prop :=
  ∀ b a : ℝ, 1 < b → 1 < a → ∀ θ : ℕ → ℝ, IntervalInput (curve b a θ) 1

private theorem length_Icc {R : ℝ} (hR : 0 < R) : volume (Icc (-R) R) ≠ 0 :=
  (Measure.measure_pos_of_nonempty_interior volume
    (by rw [interior_Icc]; exact ⟨0,neg_lt_zero.mpr hR,hR⟩)).ne'

theorem IntervalInput.restrict {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] {F : ℝ → X} {d : ℝ}
    (H : IntervalInput F d) (hf : Continuous F)
    {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    SmallBalls (observed F E) d := by
  obtain ⟨C,hC⟩ := hE.exists_norm_le
  let R := |C|+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hi := isBounded_Icc (-R) R
  have sub : E ⊆ Icc (-R) R := by
    intro x hx
    have H' := hC x hx
    rw [Real.norm_eq_abs] at H'
    exact abs_le.mp (H'.trans ((le_abs_self C).trans (by dsimp [R];linarith)))
  let := observed_probability hf hi (length_Icc hR)
  let := observed_probability hf hE hp
  have ac : lengthLaw E ≪ lengthLaw (Icc (-R) R) :=
    Measure.smul_absolutelyContinuous.trans ((Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume sub)).trans
        (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr
          (hi.measure_lt_top (μ := volume)).ne)))
  exact (H R hR).of_ac (ac.map hf.measurable)

theorem theoremA_iff_inputs :
    TheoremA ↔ RoughGraphInput ∧ CriticalImageInput ∧ SmoothImageInput := by
  constructor
  · intro H
    refine ⟨?_,?_,?_⟩
    · intro b a hb ha ha1 θ R hR
      have h := (H b a hb ha θ _ (isBounded_Icc _ _) measurableSet_Icc.nullMeasurableSet
        (length_Icc hR)).1 ha1.le 0 (by exact LocallyLipschitz.const (0:ℂ))
      simpa only [add_zero] using h.2.2.2.smallBalls
    · intro b hb θ g hg R hR
      have h := (H b 1 hb zero_lt_one θ _ (isBounded_Icc _ _) measurableSet_Icc.nullMeasurableSet
        (length_Icc hR)).1 le_rfl g hg
      simpa using h.1.2.2.smallBalls
    · intro b a hb ha θ R hR
      exact ((H b a hb (zero_lt_one.trans ha) θ _ (isBounded_Icc _ _)
        measurableSet_Icc.nullMeasurableSet (length_Icc hR)).2 ha).1.2.2.smallBalls
  · rintro ⟨rough,critical,smooth⟩ b a hb ha θ E hE _ hp
    have hf := continuous_curve hb ha θ
    constructor
    · intro ha1 g hg
      rcases ha1.eq_or_lt with rfl|ha1'
      · have small := (critical b hb θ g hg).restrict (hf.add hg.continuous) hE hp
        have h := And.intro (image_endpoint_of_mass hb le_rfl θ hg hE hp small)
          (graph_endpoint_dimensions hb (le_refl (1:ℝ)) θ hg hE hp)
        norm_num at h ⊢
        exact h
      · exact rough_of_unperturbed_graph hb ha ha1' θ hE hp
          ((rough b a hb ha ha1' θ).restrict (continuous_id.prodMk hf) hE hp) hg
    · intro h
      have hz : LocallyLipschitz (0 : ℝ → ℂ) := LocallyLipschitz.const (0:ℂ)
      have small := (smooth b a hb h θ).restrict hf hE hp
      have image := image_endpoint_of_mass hb h.le θ hz hE hp (by simpa using small)
      simpa only [add_zero] using And.intro image (graph_endpoint_dimensions hb h.le θ hz hE hp)

/-- The only input about the series needed for the slicing step. -/
theorem plus_graph_input (H : RoughGraphInput) {b a : ℝ} (hb : 1 < b) (ha : 0 < a)
    (ha' : a < 1/2) :
    Dimensions (track (plusCurve b a)) (Icc (0:ℝ) 1) (3-2*a) := by
  have h1 : a < 1 := by linarith
  have he : min (3-2*a) (1/a) = 3-2*a :=
    min_eq_left ((le_div_iff₀ ha).mpr (by nlinarith [mul_pos (show 0 < 1-2*a by linarith) (show 0 < 1-a by linarith)]))
  have hp : volume (Icc (0:ℝ) 1) ≠ 0 := by simp
  have bd := isBounded_Icc (0:ℝ) 1
  have h := rough_of_unperturbed_graph hb ha h1 (0 : ℕ → ℝ) bd hp
    ((H b a hb ha h1 0).restrict (continuous_id.prodMk (continuous_curve hb ha 0)) bd hp)
    firstWave_lipschitz.neg
  rw [he] at h
  exact h.2

end ComplexWeierstrass
