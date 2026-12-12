import ComplexWeierstrass.BallRestriction

/-! Uniform control before and after the affine rescaling in §5. -/
noncomputable section
namespace ComplexWeierstrass.Fibres
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer
open scoped ENNReal ProbabilityTheory Topology

def expand (c : Plane) (r : ℝ) (y : Plane) : Plane := c + r • y

theorem expand_ball {r : ℝ} (hr : 1 ≤ r) (y c : Plane) (δ : ℝ) :
    expand c r ⁻¹' ball y δ ⊆ ball (r⁻¹ • (y-c)) δ := by
  intro u hu
  have hp := zero_lt_one.trans_le hr
  have e : y = c+r • (r⁻¹ • (y-c)) := by rw [smul_inv_smul₀ hp.ne'];abel
  have h : dist (c+r • u) y < δ := hu
  rw [e,dist_add_left,dist_smul₀,Real.norm_of_nonneg hp.le] at h
  exact mem_ball.mpr ((le_mul_of_one_le_left dist_nonneg hr).trans_lt h)

theorem expand_strip {r : ℝ} (hr : 1 ≤ r) (a c z : ℝ) (p : Plane) (δ : ℝ) :
    expand p r ⁻¹' strip a c z δ ⊆ strip a c ((z-(frame a c p).2)/r) δ := by
  intro u hu
  have hp := zero_lt_one.trans_le hr
  have e : (frame a c (expand p r u)).2-z =
      r*((frame a c u).2-(z-(frame a c p).2)/r) := by
    simp only [frame,expand,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp
    ring
  change |(frame a c (expand p r u)).2-z| ≤ δ at hu
  rw [e,abs_mul,abs_of_pos hp] at hu
  exact (le_mul_of_one_le_left (abs_nonneg _) hr).trans hu

variable {X : Type*} [MeasurableSpace X] {b l : ℝ} {V : X → PhaseTorus}
  {p : X → Plane} {r : X → ℝ}

theorem measurable_family (b l : ℝ) (mV : Measurable V) :
    Measurable (Function.uncurry (fun x => planar b l (V x))) := by
  have h (U : X → PhaseTorus) (mU : Measurable U) :
      Measurable (fun z : X × ℝ => circleIncrement b l (U z.1) z.2) := by
    simpa only [Function.comp_def] using
      (measurable_circleIncrement b l).comp ((mU.comp measurable_fst).prodMk measurable_snd)
  exact (h V mV).prodMk (h (offset ∘ V) (continuous_offset.measurable.comp mV))

def observedHeight (b l : ℝ) (V : X → PhaseTorus) (p : X → Plane) (r : X → ℝ)
    (x : X) (u : ℝ) := expand (p x) (r x) (planar b l (V x) u)

theorem measurable_height (b l : ℝ) (mV : Measurable V) (mp : Measurable p) (mr : Measurable r) :
    Measurable (Function.uncurry (observedHeight b l V p r)) :=
  (mp.comp measurable_fst).add ((mr.comp measurable_fst).smul (measurable_family b l mV))

theorem common_input {s t : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : 0 ≤ s) (ht : 0 < t) (ht1 : t < 1) (mV : Measurable V)
    (p : X → Plane) (hr : ∀ x, 1 ≤ r x) :
    let Z := observedHeight b l V p r
    ∃ (D : ℕ → Set (X × ℝ)) (B : ℕ → ℝ), (∀ j, MeasurableSet (D j)) ∧ Monotone D ∧
      (∀ j, 0 < B j) ∧
      (∀ x d, s=0 ∨ (s < d ∧ SmallBalls (imageLaw b l (V x) (Icc 0 1)) d) →
        ∀ᵐ u ∂length, ∃ j, (x,u) ∈ D j) ∧
      (∀ j x y δ, 0 < δ → δ ≤ 1 →
        length (Z x ⁻¹' ball y δ ∩ {u | (x,u) ∈ D j}) ≤ ENNReal.ofReal (B j*δ^s)) ∧
      ∀ j x a c, a^2+c^2=1 → ∀ z δ, 0 < δ → δ ≤ 1 →
        length (Z x ⁻¹' strip a c z δ ∩ {u | (x,u) ∈ D j}) ≤ ENNReal.ofReal (B j*δ^t) := by
  obtain ⟨E,A,closed,mono,_,full,pos,h⟩ := common_measures hb hl hl' ht ht1
  let G (j : ℕ) := ballSet (fun x => planar b l (V x)) s j
  let D (j : ℕ) := G j ∩ (fun w : X × ℝ => (V w.1,w.2)) ⁻¹' E j
  let B (j : ℕ) := max (cost s j) (A j)
  have m := measurable_family b l mV
  have inc : Monotone G := ballSet_mono _ _
  refine ⟨D,B,fun j => (measurable_ballSet m _ j).inter
    (((mV.comp measurable_fst).prodMk measurable_snd) (closed j).measurableSet),
    fun _ _ ij _ hp => ⟨inc ij hp.1,mono ij hp.2⟩,fun j => (pos j).trans_le (le_max_right _ _),?_,?_,?_⟩
  · intro x d hx
    filter_upwards [ballSet_full m hs (d:=d) x hx,full (V x)] with u h₁ h₂
    obtain ⟨j,hj⟩ := h₁
    obtain ⟨k,hk⟩ := h₂
    exact ⟨max j k,inc (le_max_left _ _) hj,mono (le_max_right _ _) hk⟩
  · intro j x y δ hδ hδ'
    have H := ballSet_bound m hs x j ((r x)⁻¹ • (y-p x)) δ hδ hδ'
    refine (measure_mono ?_).trans (H.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
    exact fun _ hu => ⟨expand_ball (hr x) _ _ _ hu.1,hu.2.1⟩
  · intro j x a c hunit z δ hδ hδ'
    let z' := (z-(frame a c (p x)).2)/r x
    have H := h j (V x) a c hunit z' δ hδ hδ'
    unfold imageLaw at H
    rw [Measure.map_apply (measurable_planar _ _ _) (measurable_strip _ _ _ _),
      Measure.restrict_apply ((measurable_planar _ _ _) (measurable_strip _ _ _ _))] at H
    refine (Measure.restrict_le_self _).trans ((measure_mono ?_).trans (H.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))))
    exact fun _ hu => ⟨expand_strip (hr x) _ _ _ _ _ hu.1,hu.2.2⟩

end ComplexWeierstrass.Fibres
