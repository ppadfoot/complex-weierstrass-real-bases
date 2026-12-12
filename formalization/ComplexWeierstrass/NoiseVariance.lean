import ComplexWeierstrass.SoftBall
import Mathlib.Probability.Moments.Variance

/-! Second moments of each normalized half sum, with no identity
assumption on the laws of the individual summands. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass.StripProof MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {n : ℕ} {D c : ℝ}

theorem scalar_variance (hn : 0 < n) (F : Fin n → X → ℝ)
    (hc : ∀ i, Continuous (F i)) (hd : ∀ i x y, |F i x - F i y| ≤ D) :
    variance (fun x : Fin n → X => (Real.sqrt n)⁻¹ * ∑ i, F i (x i)) (copies μ n) ≤ D^2 := by
  let w := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  have hv (i : Fin n) : variance (F i) μ ≤ D^2 := by
    have H (x : X) : F i x ∈ Icc (F i w-D) (F i w+D) := by
      have hh := abs_le.mp (hd i x w)
      constructor <;> linarith
    refine (variance_le_sq_of_bounded (ae_of_all μ H) (hc i).aemeasurable).trans_eq ?_
    ring
  have lp (i : Fin n) : MemLp (F i) 2 μ :=
    (hc i).memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have h := variance_sum_pi (μ:=fun _ : Fin n => μ) lp
  have eq : (∑ i, fun x : Fin n → X => F i (x i)) = fun x => ∑ i, F i (x i) := by
    ext x;rw [Finset.sum_apply]
  rw [eq] at h
  rw [variance_const_mul,copies,h]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hv i))
    (sq_nonneg _)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,inv_pow,
    Real.sq_sqrt (by positivity),inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

def centre (μ : Measure X) (F : X → Plane) : Plane :=
  (∫ x, (F x).1 ∂μ, ∫ x, (F x).2 ∂μ)

theorem normalized_variance [SecondCountableTopology X] (hn : 0 < n) {Z : Fin n → X → Plane}
    (h : ∀ i, spread D c μ (Z i)) :
    ∫ x, sq (normalized Z x-centre (copies μ n) (normalized Z)) ∂copies μ n ≤ 2*D^2 := by
  have ha (i : Fin n) (x y : X) : |(Z i x).1-(Z i y).1| ≤ D := by
    simpa [frame] using (h i 0 (-1) (by norm_num)).2.2 x y
  have hb (i : Fin n) (x y : X) : |(Z i x).2-(Z i y).2| ≤ D := by
    simpa [frame] using (h i 1 0 (by norm_num)).2.2 x y
  have hA : variance (fun x => (normalized Z x).1) (copies μ n) ≤ D^2 := by
    simpa [normalized,total,Prod.fst_sum,Prod.snd_sum] using scalar_variance (μ:=μ) hn
      (fun i x => (Z i x).1) (fun i => (h i).continuous.fst) ha
  have hB : variance (fun x => (normalized Z x).2) (copies μ n) ≤ D^2 := by
    simpa [normalized,total,Prod.fst_sum,Prod.snd_sum] using scalar_variance (μ:=μ) hn
      (fun i x => (Z i x).2) (fun i => (h i).continuous.snd) hb
  have hz := normalized_cont h
  rw [variance_eq_integral hz.fst.aemeasurable] at hA
  rw [variance_eq_integral hz.snd.aemeasurable] at hB
  simp only [sq,centre,Prod.fst_sub,Prod.snd_sub]
  rw [integral_add,two_mul]
  · exact add_le_add hA hB
  · exact integrate ((hz.fst.sub continuous_const).pow 2)
  · exact integrate ((hz.snd.sub continuous_const).pow 2)

end ComplexWeierstrass.Noise
