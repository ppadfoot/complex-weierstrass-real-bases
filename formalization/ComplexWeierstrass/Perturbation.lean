import ComplexWeierstrass.DelayedHeight
import ComplexWeierstrass.MomentGain

/-! A family of translations with a uniform first-order estimate and
Gaussian Fourier moments. The translation law need not be invariant. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof MeasureTheory Set Transfer Noise Shear
open scoped ENNReal Topology

structure Perturbation (b l : ℝ) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [meas : MeasurableSpace Ω]
  [bor : BorelSpace Ω]
  [sc : SecondCountableTopology Ω]
  ω : Measure Ω
  [prob : IsProbabilityMeasure ω]
  act : Ω → PhaseTorus
  cont : Continuous act
  mem : ∀ z, act z ∈ phaseGroup b
  Z : PhaseTorus → Ω → Plane
  contZ : ∀ U, Continuous (Z U)
  D : ℝ
  pos : 0 < D
  bound : ∀ U z, ‖Z U z‖ ≤ D
  C : ℝ
  r : ℝ
  cp : 0 < C
  rp : 0 < r
  rs : r < 1
  approx : ∀ (U : PhaseTorus) (n : ℕ) (z : Ω) {x : ℝ}, x ∈ Icc (0:ℝ) 1 →
    let q := (b*l)⁻¹
    ‖planar b l (phaseShift^[n] (U+act z)) x - planar b l (phaseShift^[n] U) x -
      q^n • (x • Z U z)‖ ≤ q^n * (C * r^n)
  moment : ∀ β : ℝ, β < 2 → ∃ p : ℕ, 2 ≤ p ∧ ∃ K : ℝ, 0 < K ∧
    ∀ U, MomentAt ω (Z U) β p K

attribute [instance] Perturbation.top Perturbation.meas Perturbation.bor
  Perturbation.sc Perturbation.prob

theorem speed_pos {q : ℝ} (h : 0 < q) (h' : q < 1) : 0 < speed q := by
  have hh := sub_pos.mpr h'
  unfold speed;positivity

theorem past_perturbation {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p) : Nonempty (Perturbation b l) := by
  let q := (b*l)⁻¹
  have hb₀ := zero_lt_one.trans hb
  have h₀ := (inv_lt_iff_one_lt_mul₀' hb₀).mp hl
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans h₀)
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ h₀
  have hd := speed_pos hq hq'
  refine ⟨{
    Ω := group b
    ω := law b
    act := fun z => z.val
    cont := continuous_subtype_val
    mem := fun z => z.property.1
    Z := fun U => vector b l U 0
    contZ := fun U => (past_branching hb hl hl' E hp U 0).1
    D := speed q
    pos := hd
    bound := fun U z => (vector_bounds hb hl hl' U z 0 0).1
    C := curvature q
    r := b⁻¹
    cp := mul_pos hd (by positivity)
    rp := inv_pos.mpr hb₀
    rs := inv_lt_one_of_one_lt₀ hb
    approx := ?_
    moment := ?_ }⟩
  · intro U n z x hx
    rw [shift_delay hb₀.ne']
    exact delayed_error hb hl hl' U n z hx
  · intro β hβ
    have hD := sub_pos.mpr hq'
    let D := 4*Real.pi*q/(1-q)
    let c := (2*Real.pi)^2 * (q^(E.P.natDegree+1))^2/2
    obtain ⟨p,hp',K,hK,M⟩ := uniform_gaussian (law b) hq hq'
      (by unfold D;positivity : 0 ≤ D) (by unfold c;positivity : 0 < c) hβ
    exact ⟨p,hp',K,hK,fun U => M _ (past_branching hb hl hl' E hp U 0)⟩

end ComplexWeierstrass.Past
