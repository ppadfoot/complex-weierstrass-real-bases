import ComplexWeierstrass.Box

/-! Conclusions for the original maps. Theorems with a SmallBalls hypothesis
are conditional on that explicit input. No hypotheses about the exponents
or lower bounds are postulated as axioms. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

def Dimensions (F : ℝ → X) (E : Set ℝ) (d : ℝ) : Prop :=
  dimH (F '' E) = ENNReal.ofReal d ∧ BoxDimension (F '' E) d ∧ Exact (observed F E) d

theorem dimensions_of_mass {F : ℝ → X} {E : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hF : Continuous F) (hE : Bornology.IsBounded E) (hp : volume E ≠ 0)
    (hu : dimH (F '' E) ≤ ENNReal.ofReal d) (bu : UpperBox (F '' E) d)
    (up : ∀ᵐ z ∂observed F E, LocalUpper (observed F E) z d)
    (small : SmallBalls (observed F E) d) : Dimensions F E d := by
  let := observed_probability hF hE hp
  have lower := small.le_dimH (observed_image_mass hF hE hp)
  exact ⟨le_antisymm hu lower, ⟨lowerBox_of_dimH lower,bu⟩,small.exact hd up⟩

private theorem near_one {s : ℝ} (hs : 1 < s) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ 3-2*d < s ∧ 1/d < s := by
  obtain ⟨d,h,h'⟩ := exists_between (max_lt (show (3-s)/2 < 1 by linarith)
    ((div_lt_one (by linarith : 0 < s)).mpr hs))
  have hd : 1/s < d := (le_max_right _ _).trans_lt h
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := lt_trans (by positivity) hd
  refine ⟨d,hd0,h',by linarith [(le_max_left _ _).trans_lt h],?_⟩
  rw [div_lt_iff₀ hd0,mul_comm]
  exact (div_lt_iff₀ hs0).mp hd

theorem endpoint_upper {b a : ℝ} (hb : 1 < b) (ha : 1 ≤ a) (θ : ℕ → ℝ)
    {g : ℝ → ℂ} (hg : LocallyLipschitz g) {E : Set ℝ}
    (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    let f := curve b a θ + g
    UpperBox (f '' E) 1 ∧ UpperBox (spaceGraph f E) 1 ∧
    (∀ᵐ z ∂observed f E, LocalUpper (observed f E) z 1) ∧
    (∀ᵐ z ∂observed (track f) E, LocalUpper (observed (track f) E) z 1) := by
  let f := curve b a θ + g
  have aux {Y : Type} [MetricSpace Y] [MeasurableSpace Y] (μ : Measure Y)
      (H : ∀ s : ℝ, 1 < s → ∃ d < s, ∀ᵐ z ∂μ, LocalUpper μ z d) :
      ∀ᵐ z ∂μ, LocalUpper μ z 1 := by
    have B : ∀ᵐ z ∂μ, ∀ q : ℚ, 1 < (q:ℝ) →
        ∀ᶠ r : ℝ in 𝓝[>] 0, Real.log (μ (ball z r)).toReal / Real.log r ≤ (q:ℝ) := by
      apply ae_all_iff.mpr
      intro q
      by_cases h : 1 < (q:ℝ)
      · obtain ⟨d,hd,k⟩ := H q h
        exact k.mono (fun _ hz _ => hz _ hd)
      · exact .of_forall fun _ h' => (h h').elim
    filter_upwards [B] with z hz
    intro s hs
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hs
    exact (hz q hq).mono fun _ v => v.trans hq'.le
  refine ⟨?_,?_,aux _ ?_,aux _ ?_⟩ <;> intro s hs <;>
    obtain ⟨d,hd,hd1,hA,hB⟩ := near_one hs
  · exact (curve_covers hb hd hd1 (hd1.le.trans ha) θ hg hE).1.upperBox s
      ((min_le_right _ _).trans_lt hB)
  · exact (curve_covers hb hd hd1 (hd1.le.trans ha) θ hg hE).2.upperBox s
      ((min_le_left _ _).trans_lt hA)
  · exact ⟨_,(min_le_right _ _).trans_lt hB,
      (local_upper hb hd hd1 (hd1.le.trans ha) θ hg hE hp).1⟩
  · exact ⟨_,(min_le_left _ _).trans_lt hA,
      (local_upper hb hd hd1 (hd1.le.trans ha) θ hg hE hp).2⟩

/-- All three conclusions for the space graph at a = 1 and for a > 1,
including every locally Lipschitz perturbation. -/
theorem graph_endpoint_dimensions {b a : ℝ} (hb : 1 < b) (ha : 1 ≤ a)
    (θ : ℕ → ℝ) {g : ℝ → ℂ} (hg : LocallyLipschitz g) {E : Set ℝ}
    (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    Dimensions (track (curve b a θ + g)) E 1 := by
  have hf := (continuous_curve hb (zero_lt_one.trans_le ha) θ).add hg.continuous
  obtain ⟨_,B,_,U⟩ := endpoint_upper hb ha θ hg hE hp
  have h := graph_endpoint hb ha θ hg hp
  rw [← ENNReal.ofReal_one] at h
  exact dimensions_of_mass zero_lt_one (continuous_id.prodMk hf) hE hp h.le B U
    (time_smallBalls hf E)

theorem image_endpoint_of_mass {b a : ℝ} (hb : 1 < b) (ha : 1 ≤ a)
    (θ : ℕ → ℝ) {g : ℝ → ℂ} (hg : LocallyLipschitz g) {E : Set ℝ}
    (hE : Bornology.IsBounded E) (hp : volume E ≠ 0)
    (small : SmallBalls (observed (curve b a θ + g) E) 1) :
    Dimensions (curve b a θ + g) E 1 := by
  have hf := (continuous_curve hb (zero_lt_one.trans_le ha) θ).add hg.continuous
  obtain ⟨B,_,U,_⟩ := endpoint_upper hb ha θ hg hE hp
  have h := graph_endpoint hb ha θ hg hp
  rw [← ENNReal.ofReal_one] at h
  exact dimensions_of_mass zero_lt_one hf hE hp ((image_le_graph _ _).trans h.le) B U small

/-- The subcritical conclusions from the two explicit lower mass estimates. -/
theorem rough_of_mass {b a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha1 : a < 1)
    (θ : ℕ → ℝ) {g : ℝ → ℂ} (hg : LocallyLipschitz g) {E : Set ℝ}
    (hE : Bornology.IsBounded E) (hp : volume E ≠ 0)
    (image : SmallBalls (observed (curve b a θ + g) E) (min 2 (1/a)))
    (space : SmallBalls (observed (track (curve b a θ + g)) E) (min (3-2*a) (1/a))) :
    Dimensions (curve b a θ + g) E (min 2 (1/a)) ∧
    Dimensions (track (curve b a θ + g)) E (min (3-2*a) (1/a)) := by
  have hf := (continuous_curve hb ha θ).add hg.continuous
  obtain ⟨A,B⟩ := upper_bounds hb ha ha1 le_rfl θ hg E
  obtain ⟨C,D⟩ := curve_covers hb ha ha1 le_rfl θ hg hE
  obtain ⟨U,V⟩ := local_upper hb ha ha1 le_rfl θ hg hE hp
  exact ⟨dimensions_of_mass (by positivity) hf hE hp A C.upperBox U image,
    dimensions_of_mass (lt_min (by linarith) (by positivity)) (continuous_id.prodMk hf)
      hE hp B D.upperBox V space⟩

end ComplexWeierstrass
