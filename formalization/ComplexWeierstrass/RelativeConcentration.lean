import ComplexWeierstrass.TwoHalves

/-! A contraction valid at the same target centre at two scales. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass.StripProof MeasureTheory Set
open scoped ENNReal Topology

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {P : X → Plane} {Q : Y → Plane} {r B A : ℝ} {a b : Plane}

theorem coarse (hP : Continuous P) (hQ : Continuous Q)
    (vp : ∫ x, sq (P x-a) ∂μ ≤ B) (vq : ∫ y, sq (Q y-b) ∂ν ≤ B)
    (hB : 0 ≤ B) (u : Plane) :
    1 ≤ (3+6*B)*weight (a+b-u)*(∫ z, hit P Q 1 u z ∂μ.prod ν) := by
  let M := 3+6*B
  have pos : 0 < M := by unfold M;positivity
  let f (x : X) := sq (P x-a)
  let g (y : Y) := sq (Q y-b)
  have hc : Continuous f := by unfold f sq;fun_prop
  have hd : Continuous g := by unfold g sq;fun_prop
  have hi : Integrable (fun z : X × Y => 3*f z.1) (μ.prod ν) :=
    integrate (continuous_const.mul (hc.comp continuous_fst))
  have hj : Integrable (fun z : X × Y => 3*g z.2) (μ.prod ν) :=
    integrate (continuous_const.mul (hd.comp continuous_snd))
  have ht := hit_cont hP hQ zero_lt_one u
  have H : (∫ z, 2*M - (3+3*f z.1+3*g z.2) ∂μ.prod ν) ≤
      ∫ z, M^2 * weight (a+b-u) * hit P Q 1 u z ∂μ.prod ν :=
    integral_mono ((integrable_const _).sub (((integrable_const _).add hi).add hj))
      ((integrate ht).const_mul _) (fun z => lower_point _ _ _ _ _ _)
  rw [integral_sub,integral_add,integral_add,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_fun_fst f,integral_fun_snd g] at H
  · simp only [integral_const,probReal_univ,one_smul] at H
    change (∫ x, f x ∂μ) ≤ B at vp
    change (∫ y, g y ∂ν) ≤ B at vq
    rw [integral_const_mul] at H
    apply le_of_mul_le_mul_left _ pos
    unfold M at H ⊢
    linarith only [H,vp,vq]
  · exact integrable_const _
  · exact hi
  · exact (integrable_const _).add hi
  · exact hj
  · exact integrable_const _
  · exact ((integrable_const _).add hi).add hj

theorem fine (hP : Continuous P) (hQ : Continuous Q)
    (vp : ∫ x, sq (P x-a) ∂μ ≤ B) (vq : ∫ y, sq (Q y-b) ∂ν ≤ B)
    (hr : 0 < r) (ha : r^2 ≤ A)
    (bp : ∀ u, ∫ x, soft r (P x-u) ∂μ ≤ A)
    (bq : ∀ u, ∫ y, soft r (Q y-u) ∂ν ≤ A) (u : Plane) :
    weight (a+b-u) * (∫ z, hit P Q r u z ∂μ.prod ν) ≤ (6+6*B)*A := by
  let f (x : X) := sq (P x-a)
  let g (y : Y) := sq (Q y-b)
  have hc : Continuous f := by unfold f sq;fun_prop
  have hd : Continuous g := by unfold g sq;fun_prop
  have ht := hit_cont hP hQ hr u
  have hi : Integrable (fun z => f z.1 * hit P Q r u z) (μ.prod ν) :=
    integrate ((hc.comp continuous_fst).mul ht)
  have hj : Integrable (fun z => g z.2 * hit P Q r u z) (μ.prod ν) :=
    integrate ((hd.comp continuous_snd).mul ht)
  have hl : Integrable (hit P Q r u) (μ.prod ν) := integrate ht
  have h0 := (sq_nonneg r).trans ha
  have h₁ := (first_estimate hP hQ hr bq hc (fun _ => sq_nonneg' _) u).trans
    (mul_le_mul_of_nonneg_left vp h0)
  have h₂ := (second_estimate hP hQ hr bp hd (fun _ => sq_nonneg' _) u).trans
    (mul_le_mul_of_nonneg_left vq h0)
  have h₃ : (∫ z, hit P Q r u z ∂μ.prod ν) ≤ A := by
    simpa using first_estimate (μ:=μ) hP hQ hr bq (continuous_const (y:=(1:ℝ)))
      (fun _ => zero_le_one) u
  rw [← integral_const_mul]
  have k := (integrable_const (3*r^2)).add (hl.const_mul 3)
  have h := k.add (hi.const_mul 3)
  refine (integral_mono (hl.const_mul (weight (a+b-u))) (h.add (hj.const_mul 3))
    (fun z => upper_point hr (P z.1) (Q z.2) a b u)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add,integral_add,integral_add,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul]
  · rw [integral_const_mul]
    linarith only [h₁,h₂,h₃,ha]
  · exact integrable_const _
  · exact hl.const_mul _
  · exact k
  · exact hi.const_mul _
  · exact h
  · exact hj.const_mul _

theorem relative (hP : Continuous P) (hQ : Continuous Q)
    (vp : ∫ x, sq (P x-a) ∂μ ≤ B) (vq : ∫ y, sq (Q y-b) ∂ν ≤ B) (hB : 0 ≤ B)
    (hr : 0 < r) (ha : r^2 ≤ A)
    (bp : ∀ u, ∫ x, soft r (P x-u) ∂μ ≤ A)
    (bq : ∀ u, ∫ y, soft r (Q y-u) ∂ν ≤ A) (u : Plane) :
    (∫ z, hit P Q r u z ∂μ.prod ν) ≤
      ((6+6*B)*(3+6*B)*A)*(∫ z, hit P Q 1 u z ∂μ.prod ν) := by
  have h0 := (sq_nonneg r).trans ha
  apply le_of_mul_le_mul_left _ (weight_pos (a+b-u))
  refine (fine hP hQ vp vq hr ha bp bq u).trans ?_
  refine (le_mul_of_one_le_right (by positivity : 0 ≤ (6+6*B)*A)
    (coarse hP hQ vp vq hB u)).trans_eq ?_
  ring

end ComplexWeierstrass.Noise
