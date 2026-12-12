import ComplexWeierstrass.CommonStrips
import ComplexWeierstrass.Slab
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Simultaneous Frostman bounds in every orientation, for restrictions of
the actual bilateral image measures and for their dominated submeasures. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

def planar (b l : ℝ) (V : PhaseTorus) (x : ℝ) : Plane :=
  (circleIncrement b l V x,circleIncrement b l (offset V) x)

theorem measurable_planar (b l : ℝ) (V : PhaseTorus) : Measurable (planar b l V) := by
  have H (U : PhaseTorus) : Measurable (circleIncrement b l U) := by
    simpa only [Function.comp_def] using
      (measurable_circleIncrement b l).comp (measurable_prodMk_left (x:=U))
  exact (H V).prodMk (H (offset V))

private theorem angle_exists {a c : ℝ} (h : a^2+c^2=1) :
    ∃ t : ℝ, Real.cos (2*Real.pi*t) = -c ∧ Real.sin (2*Real.pi*t) = -a := by
  let z : ℂ := ⟨-c,-a⟩
  have hn : ‖z‖ = 1 := by
    have e : ‖z‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change -c * -c + -a * -a = 1
      nlinarith
    nlinarith [norm_nonneg z]
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];norm_num)
  refine ⟨z.arg/(2*Real.pi),?_⟩
  rw [mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0),Complex.cos_arg hz,Complex.sin_arg,
    hn,div_one,div_one]
  exact ⟨rfl,rfl⟩

theorem planar_rotation {b l a c : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (h : a^2+c^2=1) : ∃ τ : Turn, ∀ V x,
      (frame a c (planar b l V x)).2 = circleIncrement b l (rotate V τ) x := by
  obtain ⟨t,hc,ha⟩ := angle_exists h
  refine ⟨↑t,fun V x => ?_⟩
  let φ : ℤ → ℝ := fun i => AddCircle.equivIco 1 0 (V i)
  have he (i : ℤ) : (↑(φ i) : Turn) = V i := AddCircle.coe_equivIco
  have ho : offset V = fun i => (↑(φ i-1/4) : Turn) := by
    funext i;rw [AddCircle.coe_sub,he]; rfl
  have hr : rotate V ↑t = fun i => (↑(φ i+t) : Turn) := by
    funext i;rw [AddCircle.coe_add,he]; rfl
  change -c*circleIncrement b l V x + a*circleIncrement b l (offset V) x =
    circleIncrement b l (rotate V ↑t) x
  rw [ho,hr,circleIncrement_of_real,circleIncrement_of_real]
  change -c*bilateralIncrement b l φ x + _ = _
  unfold bilateralIncrement
  rw [← tsum_mul_left,← tsum_mul_left,← ((summable_incrementTerm hb hl hl' φ x).mul_left (-c)).tsum_add
    ((summable_incrementTerm hb hl hl' (fun i => φ i-1/4) x).mul_left a)]
  apply tsum_congr
  intro i
  have trig (v : ℝ) : Real.cos (2*Real.pi*(v+t)) =
      -c * Real.cos (2*Real.pi*v) + a * Real.cos (2*Real.pi*(v-1/4)) := by
    rw [mul_add,Real.cos_add,hc,ha,
      show 2*Real.pi*(v-1/4) = 2*Real.pi*v - Real.pi/2 by ring,Real.cos_sub_pi_div_two]
    ring
  unfold incrementTerm
  rw [show φ i+t+b^i*x=φ i+b^i*x+t by ring,show φ i-1/4+b^i*x=φ i+b^i*x-1/4 by ring,
    trig,trig]
  ring

def strip (a c z r : ℝ) : Set Plane := {y | |(frame a c y).2-z| ≤ r}

theorem measurable_strip (a c z r : ℝ) : MeasurableSet (strip a c z r) := by
  apply measurableSet_le _ measurable_const
  unfold frame
  fun_prop

def imageLaw (b l : ℝ) (V : PhaseTorus) (D : Set ℝ) := (volume.restrict D).map (planar b l V)

def StripBound (μ : Measure Plane) (B t : ℝ) : Prop :=
  ∀ a c : ℝ, a^2+c^2=1 → ∀ z r : ℝ, 0 < r → r ≤ 1 →
    μ (strip a c z r) ≤ ENNReal.ofReal (B*r^t)

theorem common_measures {b l t : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (ht : 0 < t) (ht1 : t < 1) :
    ∃ (E : ℕ → Set (PhaseTorus × ℝ)) (B : ℕ → ℝ),
      (∀ j, IsClosed (E j)) ∧ Monotone E ∧
      (∀ j, E j ⊆ univ ×ˢ Icc (0:ℝ) 1) ∧
      (∀ V, ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), ∃ j, (V,x) ∈ E j) ∧
      (∀ j, 0 < B j) ∧
      ∀ j V, StripBound (imageLaw b l V {x | (V,x) ∈ E j}) (B j) t := by
  obtain ⟨E,B,closed,mono,sub,full,pos,h⟩ := common_strips hb hl hl' ht ht1
  refine ⟨E,B,closed,mono,sub,full,pos,?_⟩
  intro j V a c unit z r hr hr'
  obtain ⟨τ,hτ⟩ := planar_rotation hb hl hl' unit
  unfold imageLaw
  rw [Measure.map_apply (measurable_planar _ _ _) (measurable_strip _ _ _ _),
    Measure.restrict_apply ((measurable_planar _ _ _) (measurable_strip _ _ _ _))]
  refine (measure_mono ?_).trans (h j V τ z r hr hr')
  intro x hx
  refine ⟨hx.2,?_⟩
  rw [← hτ]
  exact hx.1

theorem StripBound.dominate {μ ν : Measure Plane} {B t K : ℝ} (h : StripBound μ B t)
    (hK : 0 ≤ K) (dom : ν ≤ ENNReal.ofReal K • μ) : StripBound ν (K*B) t := by
  intro a c unit z r hr hr'
  refine (dom _).trans ?_
  rw [Measure.smul_apply,smul_eq_mul,mul_assoc,ENNReal.ofReal_mul hK]
  exact mul_le_mul_right (h a c unit z r hr hr') _

theorem StripBound.pair {μ ν : Measure Plane} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B t a c L R : ℝ} (hB : 0 ≤ B)
    (hμ : StripBound μ B t) (hν : StripBound ν B t)
    (unit : a^2+c^2=1) (hL : 0 < L) (hR : 1 ≤ R) :
    ∫ v in slab a c L R, ‖fourier μ v‖ * ‖fourier ν v‖ ≤
      Real.exp 2 * Real.pi^2 * L * R * (B*(R⁻¹)^t) * (μ.real univ + ν.real univ) := by
  have hR₀ := zero_lt_one.trans_le hR
  have h (κ : Measure Plane) (hk : StripBound κ B t) (z : ℝ) :
      κ.real (strip a c z R⁻¹) ≤ B*(R⁻¹)^t :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hk a c unit z _ (inv_pos.mpr hR₀) (inv_le_one_of_one_le₀ hR))).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact slab_pair μ ν unit hL hR₀ (h _ hμ) (h _ hν)

end ComplexWeierstrass.Transfer
