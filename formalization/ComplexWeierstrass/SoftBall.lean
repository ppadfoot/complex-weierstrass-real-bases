import ComplexWeierstrass.IndependentSum

/-! A continuous cutoff with an inverse square tail. The bound at the
critical exponent has only a logarithmic loss. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass.StripProof MeasureTheory Set
open scoped ENNReal Topology

def soft (r : ℝ) (x : Plane) := r^2/max (r^2) (sq x)

variable {r : ℝ}
theorem soft_pos (hr : 0 < r) (x : Plane) : 0 < soft r x :=
  div_pos (by positivity) (lt_of_lt_of_le (by positivity) (le_max_left _ _))

theorem soft_le (hr : 0 < r) (x : Plane) : soft r x ≤ 1 :=
  (div_le_one (lt_of_lt_of_le (by positivity) (le_max_left (r^2) _))).mpr (le_max_left _ _)

theorem soft_weight (hr : 0 < r) (x : Plane) :
    soft r x * max (r^2) (sq x) = r^2 :=
  div_mul_cancel₀ _ (lt_of_lt_of_le (by positivity : 0 < r^2) (le_max_left _ _)).ne'

theorem soft_cont (hr : 0 < r) : Continuous (soft r) := by
  unfold soft
  apply Continuous.div continuous_const
  · unfold sq;fun_prop
  · intro x
    exact (lt_of_lt_of_le (by positivity : 0 < r^2) (le_max_left _ _)).ne'

theorem soft_mul (hr : 0 < r) (x : Plane) : soft r x * sq x ≤ r^2 :=
  (mul_le_mul_of_nonneg_left (le_max_right _ _) (soft_pos hr x).le).trans_eq (soft_weight hr x)

theorem soft_step (hr : 0 < r) (p u : Plane) :
    soft r (p-u) ≤ (1/4)*soft (2*r) (p-u) + Real.exp 2 * probe r u p := by
  by_cases h : sq (p-u) ≤ (2*r)^2
  · refine (soft_le hr _).trans ((le_trans ?_ (le_add_of_nonneg_left
      (by have := soft_pos (by positivity : 0 < 2*r) (p-u); positivity))))
    rw [probe,← Real.exp_add,Real.one_le_exp_iff,sq_smul]
    field_simp
    linarith
  · have hs : r^2 ≤ sq (p-u) := by nlinarith
    rw [soft,soft,max_eq_right hs,max_eq_right (not_le.mp h).le,
      show 1/4*((2*r)^2 / sq (p-u)) = r^2 / sq (p-u) by ring]
    exact le_add_of_nonneg_right (by unfold probe;positivity)

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [CompactSpace X] [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
  {n : ℕ} {Z : Fin n → X → Plane} {D c : ℝ}

omit [SecondCountableTopology X] in
theorem integrate {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

def loss (c : ℝ) (m : ℕ) := 1 + (m:ℝ) * (Real.exp 2 * constant c)

theorem sum_soft (hn : 0 < n) (hc : 0 < c) (hd : 0 ≤ D)
    (h : ∀ i, spread D c μ (Z i)) (u : Plane) (m : ℕ) (hr : 0 < r)
    (large : 2*D ≤ Real.pi * Real.sqrt n * r^2) (cover : 1 ≤ 2^m*r) :
    ∫ x, soft r (normalized Z x-u) ∂copies μ n ≤ loss c m * r^2 := by
  have H := normalized_cont h
  have hi {s : ℝ} (hs : 0 < s) : Integrable (fun x => soft s (normalized Z x-u)) (copies μ n) :=
    integrate ((soft_cont hs).comp (H.sub continuous_const))
  induction m generalizing r with
  | zero =>
    simp only [pow_zero,one_mul] at cover
    refine (integral_mono (hi hr) (integrable_const 1) (fun x => soft_le hr _)).trans ?_
    simp only [loss,Nat.cast_zero,zero_mul,add_zero,one_mul,integral_const,probReal_univ,one_smul]
    exact one_le_pow₀ cover
  | succ m ih =>
    have h2 : 0 < 2*r := by positivity
    have hu := ih h2 (large.trans (by gcongr;linarith)) (by rw [pow_succ,mul_assoc] at cover;exact cover)
    have hP := sum_probe hn hc hd h hr large u
    have hI : Integrable (fun x => probe r u (normalized Z x)) (copies μ n) := by
      apply integrate
      exact (show Continuous (probe r u) by unfold probe sq;fun_prop).comp H
    refine (integral_mono (hi hr) (((hi h2).const_mul (1/4)).add (hI.const_mul (Real.exp 2)))
      (fun x => soft_step hr _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add ((hi h2).const_mul _) (hI.const_mul _),integral_const_mul,integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1/4))
      (mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le)).trans_eq ?_
    simp only [loss,Nat.cast_succ];ring

end ComplexWeierstrass.Noise
