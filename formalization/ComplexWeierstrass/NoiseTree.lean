import ComplexWeierstrass.RelativeConcentration

/-! Local two-scale contraction on a product of Haar cosets. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass.StripProof MeasureTheory Set
open scoped ENNReal Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {D c r s : ℝ} {n m : ℕ}

omit [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem spread.shrink {F : X → Plane} (hs : 0 < s) (h : spread (s*D) (s^2*c) μ F) :
    spread D c μ (fun z => s⁻¹ • F z) := by
  intro a d unit
  have hh := (h a d unit).affine 0 hs
  have e (z : X) : (frame a d (s⁻¹ • F z)).2 = ((frame a d (F z)).2 - 0)/s := by
    simp [frame];field_simp
  simp_rw [e]
  rwa [mul_div_cancel_left₀ D hs.ne',mul_div_cancel_left₀ c (by positivity : s^2 ≠ 0)] at hh

def factor (D c : ℝ) (m : ℕ) :=
  (6+6*(2*D^2))*(3+6*(2*D^2))*loss c m

theorem factor_pos (D : ℝ) (hc : 0 < c) (m : ℕ) : 0 < factor D c m := by
  unfold factor loss constant;positivity

theorem half_step (hn : 0 < n) (hc : 0 < c) (hd : 0 ≤ D)
    {Z W : Fin n → X → Plane} (h : ∀ i, spread D c μ (Z i)) (g : ∀ i, spread D c μ (W i))
    (hr : 0 < r) (large : 2*D ≤ Real.pi * Real.sqrt n * r^2) (cover : 1 ≤ 2^m*r) (u : Plane) :
    let π := (copies μ n).prod (copies μ n)
    (∫ z, hit (normalized Z) (normalized W) r u z ∂π) ≤
      factor D c m * r^2 * (∫ z, hit (normalized Z) (normalized W) 1 u z ∂π) := by
  have ha : r^2 ≤ loss c m * r^2 := by
    apply le_mul_of_one_le_left (sq_nonneg _)
    unfold loss constant
    exact le_add_of_nonneg_right (by positivity)
  have he := relative (normalized_cont h) (normalized_cont g)
    (normalized_variance hn h) (normalized_variance hn g) (by positivity)
    hr ha (fun y => sum_soft hn hc hd h y m hr large cover)
      (fun y => sum_soft hn hc hd g y m hr large cover) u
  simpa only [factor,mul_assoc] using he

theorem soft_rescale (hs : 0 < s) (r : ℝ) (p : Plane) :
    soft r (s⁻¹ • p) = soft (s*r) p := by
  unfold soft
  rw [sq_smul,inv_pow,← div_eq_inv_mul,show r^2 = (s*r)^2/s^2 by field_simp,
    max_div_div_right (by positivity : 0 ≤ s^2)]
  field_simp

abbrev twins (X : Type*) (n : ℕ) := (Fin n → X) × (Fin n → X)

def pairLaw (μ : Measure X) (n : ℕ) := (copies μ n).prod (copies μ n)

instance (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (pairLaw μ n) := by
  unfold pairLaw;infer_instance

def combined (Z : X → Plane) (x : twins X n) :=
  normalized (fun _ => Z) x.1 + normalized (fun _ => Z) x.2

omit [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace X] in
theorem combined_cont {Z : X → Plane} (h : Continuous Z) (n : ℕ) : Continuous (combined (n:=n) Z) := by
  have H : Continuous (normalized (n:=n) (fun _ => Z)) := by
    unfold normalized total
    exact (continuous_const (y := (Real.sqrt n)⁻¹)).smul
      (continuous_finsetSum _ fun i _ => h.comp (continuous_apply i))
  exact (H.comp continuous_fst).add (H.comp continuous_snd)

variable [AddCommGroup X] [IsTopologicalAddGroup X]

def repeatMap (L : X → X) (x : twins X n) : twins X n :=
  ((fun i => L (x.1 i)),(fun i => L (x.2 i)))

def summands (s : ℝ) (Z : X → Plane) (L : X → X) (u : Fin n → X) (i : Fin n) (x : X) :=
  s⁻¹ • Z (u i + L x)

omit [TopologicalSpace X] [BorelSpace X] [MeasurableSpace X] [CompactSpace X]
    [SecondCountableTopology X] [IsTopologicalAddGroup X] in
theorem normalized_summands (s : ℝ) (Z : X → Plane) (L : X → X) (u x : Fin n → X) :
    normalized (summands s Z L u) x =
      s⁻¹ • normalized (fun _ => Z) (u + fun i => L (x i)) := by
  unfold normalized total summands
  simp only [← Finset.smul_sum,Pi.add_apply,smul_comm (Real.sqrt n)⁻¹ s⁻¹]

omit [TopologicalSpace X] [BorelSpace X] [MeasurableSpace X] [CompactSpace X]
    [SecondCountableTopology X] [IsTopologicalAddGroup X] in
theorem scaled_hit (hs : 0 < s) (Z : X → Plane) (L : X → X)
    (w : twins X n) (u : Plane) (r : ℝ) (x : twins X n) :
    hit (normalized (summands s Z L w.1)) (normalized (summands s Z L w.2)) r (s⁻¹ • u) x =
      soft (s*r) (combined Z (w+repeatMap L x)-u) := by
  rw [hit,normalized_summands,normalized_summands,← smul_add,← smul_sub,soft_rescale hs]
  rfl

omit [IsTopologicalAddGroup X] in
theorem on_coset (hn : 0 < n) (hc : 0 < c) (hd : 0 ≤ D) (hs : 0 < s)
    (Z : X → Plane) (L : X → X)
    (h : ∀ y, spread (s*D) (s^2*c) μ (fun x => Z (y+L x)))
    (hr : 0 < r) (large : 2*D ≤ Real.pi * Real.sqrt n * r^2)
    (cover : 1 ≤ 2^m*r) (u : Plane) (w : twins X n) :
    (∫ x, soft (s*r) (combined Z (w+repeatMap L x)-u) ∂pairLaw μ n) ≤
      factor D c m * r^2 * (∫ x, soft s (combined Z (w+repeatMap L x)-u) ∂pairLaw μ n) := by
  have H (v : Fin n → X) (i : Fin n) : spread D c μ (summands s Z L v i) :=
    spread.shrink hs (h _)
  have hh := half_step hn hc hd (H w.1) (H w.2) hr large cover (s⁻¹ • u)
  simpa only [scaled_hit hs,mul_one,pairLaw] using hh

end ComplexWeierstrass.Noise
