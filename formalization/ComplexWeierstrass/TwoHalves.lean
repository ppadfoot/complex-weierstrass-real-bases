import ComplexWeierstrass.NoiseVariance

/-! A two-scale estimate for a sum of two independent random vectors.
We compare at a fixed centre using a kernel with an inverse square tail.
Only second moments of the two halves are used. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass.StripProof MeasureTheory Set
open scoped ENNReal Topology

theorem three (x y z : Plane) : sq (x+y+z) ≤ 3*(sq x + sq y + sq z) := by
  simp only [sq,Prod.fst_add,Prod.snd_add]
  nlinarith [sq_nonneg (x.1-y.1),sq_nonneg (x.1-z.1),sq_nonneg (y.1-z.1),
    sq_nonneg (x.2-y.2),sq_nonneg (x.2-z.2),sq_nonneg (y.2-z.2)]

def weight (x : Plane) := max 1 (sq x)

theorem weight_pos (x : Plane) : 0 < weight x :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem translate (x y z : Plane) :
    weight (x+y+z) ≤ 3*weight x + 3*sq y + 3*sq z := by
  have ha := sq_nonneg' y
  have hb := sq_nonneg' z
  have h : 1 ≤ weight x := le_max_left _ _
  apply max_le
  · linarith
  · linarith [three x y z,show sq x ≤ weight x from le_max_right _ _]

theorem upper_point {r : ℝ} (hr : 0 < r) (P Q a b u : Plane) :
    weight (a+b-u) * soft r (P+Q-u) ≤
      3*r^2 + 3*soft r (P+Q-u) + 3*(sq (P-a)*soft r (P+Q-u)) +
        3*(sq (Q-b)*soft r (P+Q-u)) := by
  have h := translate (P+Q-u) (a-P) (b-Q)
  rw [show P+Q-u+(a-P)+(b-Q)=a+b-u by abel,
      show sq (a-P) = sq (P-a) by simp [sq];ring,
      show sq (b-Q) = sq (Q-b) by simp [sq];ring] at h
  have e : weight (P+Q-u) ≤ 1 + sq (P+Q-u) :=
    max_le (le_add_of_nonneg_right (sq_nonneg' _)) (le_add_of_nonneg_left zero_le_one)
  have hh := (soft_pos hr (P+Q-u)).le
  linarith only [mul_le_mul_of_nonneg_right h hh,mul_le_mul_of_nonneg_right e hh,
    soft_mul hr (P+Q-u)]

theorem lower_point (P Q a b u : Plane) (M : ℝ) :
    2*M - (3+3*sq (P-a)+3*sq (Q-b)) ≤ M^2 * weight (a+b-u) * soft 1 (P+Q-u) := by
  have h := translate (a+b-u) (P-a) (Q-b)
  rw [show a+b-u+(P-a)+(Q-b)=P+Q-u by abel] at h
  have hb : 1 ≤ weight (a+b-u) := le_max_left _ _
  let B := weight (a+b-u)
  let W := weight (P+Q-u)
  have hh : W ≤ (3+3*sq (P-a)+3*sq (Q-b))*B := by
    unfold B W
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg' (P-a)),
      mul_le_mul_of_nonneg_left hb (sq_nonneg' (Q-b))]
  have pos := weight_pos (P+Q-u)
  have pos' := weight_pos (a+b-u)
  rw [soft,one_pow]
  change _ ≤ M^2 * B * (1/W)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ pos]
  apply le_of_mul_le_mul_right _ pos'
  change _ * B ≤ _ * B
  nlinarith only [sq_nonneg (M*B-W),mul_le_mul_of_nonneg_left hh pos.le]

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {P : X → Plane} {Q : Y → Plane} {r : ℝ}

def hit (P : X → Plane) (Q : Y → Plane) (r : ℝ) (u : Plane) (z : X × Y) :=
  soft r (P z.1 + Q z.2-u)

omit [SecondCountableTopology X] [SecondCountableTopology Y] [MeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [CompactSpace X] [CompactSpace Y] in
theorem hit_cont (hP : Continuous P) (hQ : Continuous Q) (hr : 0 < r) (u : Plane) :
    Continuous (hit P Q r u) :=
  (soft_cont hr).comp (((hP.comp continuous_fst).add (hQ.comp continuous_snd)).sub continuous_const)

theorem first_estimate (hP : Continuous P) (hQ : Continuous Q) (hr : 0 < r)
    {A : ℝ} (h : ∀ u, ∫ y, soft r (Q y-u) ∂ν ≤ A)
    {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (u : Plane) :
    ∫ z, g z.1 * hit P Q r u z ∂μ.prod ν ≤ A * ∫ x, g x ∂μ := by
  have hi : Integrable (fun z => g z.1 * hit P Q r u z) (μ.prod ν) :=
    integrate ((hg.comp continuous_fst).mul (hit_cont hP hQ hr u))
  rw [integral_prod _ hi,mul_comm A,← integral_mul_const]
  refine integral_mono hi.integral_prod_left ((integrate hg).mul_const A) ?_
  intro x
  simp only [hit,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (hg0 _)
  simpa only [show ∀ y, Q y - (u-P x) = P x+Q y-u by intro y;abel] using h (u-P x)

theorem second_estimate (hP : Continuous P) (hQ : Continuous Q) (hr : 0 < r)
    {A : ℝ} (h : ∀ u, ∫ x, soft r (P x-u) ∂μ ≤ A)
    {g : Y → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (u : Plane) :
    ∫ z, g z.2 * hit P Q r u z ∂μ.prod ν ≤ A * ∫ y, g y ∂ν := by
  have hi : Integrable (fun z => g z.2 * hit P Q r u z) (μ.prod ν) :=
    integrate ((hg.comp continuous_snd).mul (hit_cont hP hQ hr u))
  rw [integral_prod_symm _ hi,mul_comm A,← integral_mul_const]
  refine integral_mono hi.integral_prod_right ((integrate hg).mul_const A) ?_
  intro y
  simp only [hit,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (hg0 _)
  simpa only [show ∀ x, P x - (u-Q y) = P x+Q y-u by intro x;abel] using h (u-Q y)

end ComplexWeierstrass.Noise
