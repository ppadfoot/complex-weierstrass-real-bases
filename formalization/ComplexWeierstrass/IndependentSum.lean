import ComplexWeierstrass.GaussianProbe

/-! Uniform concentration for independent sums. The laws of the individual
summands can depend on different preceding histories. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass.StripProof MeasureTheory Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

def copies (μ : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

instance (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (copies μ n) := by unfold copies;infer_instance

def total (Z : Fin n → X → Plane) (x : Fin n → X) := ∑ i, Z i (x i)

def normalized (Z : Fin n → X → Plane) (x : Fin n → X) :=
  (Real.sqrt n)⁻¹ • total Z x

theorem char_sum (v : Plane) (x : Fin n → Plane) (s : Finset (Fin n)) :
    character (dot (∑ i ∈ s, x i) v) = ∏ i ∈ s, character (dot (x i) v) := by
  induction s using Finset.induction_on with
  | empty => simp [dot,character]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,← ih,← character_add]
    congr 1
    simp [dot,add_mul];ring

theorem spectrum_sum (μ : Measure X) [IsProbabilityMeasure μ] (Z : Fin n → X → Plane)
    (v : Plane) :
    spectrum (copies μ n) (normalized Z) v =
    ∏ i, spectrum μ (Z i) ((Real.sqrt n)⁻¹ • v) := by
  unfold spectrum copies normalized total
  simp_rw [dot_smul,char_sum]
  exact integral_fintype_prod_eq_prod (μ:=fun _ : Fin n => μ)
    (fun i z => character (dot (Z i z) ((Real.sqrt n)⁻¹ • v)))

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
  {Z : Fin n → X → Plane} {D c r : ℝ}

omit [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [IsProbabilityMeasure μ] in
theorem normalized_cont (h : ∀ i, spread D c μ (Z i)) : Continuous (normalized Z) := by
  unfold normalized total
  exact (continuous_const (y := (Real.sqrt n)⁻¹)).smul (continuous_finsetSum _ fun i _ =>
    (h i).continuous.comp (continuous_apply i))

theorem sum_gaussian (hn : 0 < n) (h : ∀ i, spread D c μ (Z i)) (v : Plane)
    (hv : Real.sqrt (sq v) * D ≤ Real.pi * Real.sqrt n) :
    ‖spectrum (copies μ n) (normalized Z) v‖ ≤ Real.exp (-(c/Real.pi^2)*sq v) := by
  let m := Real.sqrt n
  have hm : 0 < m := by unfold m;positivity
  have hm2 : m^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have he : Real.sqrt (sq (m⁻¹ • v)) * D ≤ Real.pi := by
    rw [sq_smul,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),mul_assoc,
      inv_mul_le_iff₀ hm,mul_comm m]
    exact hv
  rw [spectrum_sum,norm_prod]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod (fun i _ => sq_nonneg _) (fun i _ =>
    (h i).gaussian (m⁻¹ • v) he)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,← Real.exp_nat_mul, sq_smul,
    pow_two (Real.exp _),← Real.exp_add,← hm2]
  congr 1
  field_simp
  ring

def constant (c : ℝ) := 1/(2*(c/Real.pi^2))+2

theorem sum_probe (hn : 0 < n) (hc : 0 < c) (hd : 0 ≤ D)
    (h : ∀ i, spread D c μ (Z i)) (hr : 0 < r)
    (large : 2*D ≤ Real.pi * Real.sqrt n * r^2) (u : Plane) :
    ∫ x, probe r u (normalized Z x) ∂copies μ n ≤ constant c * r^2 := by
  refine (probe_bound (μ:=copies μ n) (normalized_cont h) r u).trans
    (gaussian_tail (a:=c/Real.pi^2) (by positivity) hr _ (fun _ => norm_nonneg _)
      (fun _ => trivial_bound _ _ _) ?_)
  intro v hv
  have hs : Real.sqrt (sq v) ≤ 2/r :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by rw [div_pow];norm_num;exact hv⟩)
  have eq : Real.sqrt (sq (r⁻¹ • v)) * D ≤ Real.pi * Real.sqrt n := by
    rw [sq_smul,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ r⁻¹)) hd).trans ?_
    field_simp
    linarith
  refine (sum_gaussian hn h _ eq).trans_eq ?_
  rw [sq_smul,bell_zero]
  congr 1
  ring

end ComplexWeierstrass.Noise
