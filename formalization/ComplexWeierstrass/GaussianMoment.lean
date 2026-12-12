import ComplexWeierstrass.PastMoment

/-! A Gaussian version of the moment estimate avoids a separate
inversion theorem for a compactly supported Fourier majorant. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass Weierstrass.StripProof MeasureTheory Set
open scoped ENNReal Topology ComplexConjugate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Z : X → Plane} {q D c β : ℝ}

omit [IsProbabilityMeasure μ] in
theorem spectrum_neg (v : Plane) :
    ‖spectrum μ Z (-v)‖ = ‖spectrum μ Z v‖ := by
  have he (z : X) : character (dot (Z z) (-v)) = conj (character (dot (Z z) v)) := by
    rw [show dot (Z z) (-v) = 0-dot (Z z) v by simp [dot];ring,character_sub]
    simp [character]
  unfold spectrum
  simp_rw [he,integral_conj]
  exact norm_star _

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology X] [AddCommGroup X] [IsTopologicalAddGroup X]
    [Measure.IsAddLeftInvariant μ]

def GaussianMoment (μ : Measure X) (Z : X → Plane) (β : ℝ) :=
  ∃ p : ℕ, 2 ≤ p ∧ ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    ∫ v, ‖spectrum μ Z (R • v)‖^p ∂gaussian ≤ C / R^β

theorem uniform_gaussian (μ : Measure X) [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]
    (hq : 0 < q) (hq' : q < 1) (hd : 0 ≤ D) (hc : 0 < c) (hb : β < 2) :
    ∃ p : ℕ, 2 ≤ p ∧ ∃ C : ℝ, 0 < C ∧ ∀ Z : X → Plane, branching μ q D c Z →
      ∀ R : ℝ, 1 ≤ R → ∫ v, ‖spectrum μ Z (R • v)‖^p ∂gaussian ≤ C / R^β := by
  have hρ := sub_pos.mpr hb
  obtain ⟨L,m,n,hL,hn,large,cover,small⟩ := parameters hq hq' D c hρ
  let r := q^L
  have hr : 0 < r := by unfold r;positivity
  have hr' : r < 1 := pow_lt_one₀ hq.le hq' hL.ne'
  refine ⟨(n+n)*2,by omega,2*Real.exp 1*Real.pi*r⁻¹^2,by positivity,?_⟩
  intro Z H R hR
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near_of_lt_one (inv_pos.mpr hR')
    (inv_le_one_of_one_le₀ hR) hr hr'
  let ν := (pairLaw μ n).map (fullSum Z)
  have bd (y : Plane) : ν.real (box y R⁻¹) ≤ 2*(factor D c m * r^2)^k :=
    (boxes H.1 hn (pow_pos hr k) hk' y).trans
      (mul_le_mul_of_nonneg_left (iterate H hn hc hd hq L large cover _ k) (by norm_num))
  have eq : ν.real univ = 1 := by
    simp [ν,Measure.real_def,Measure.map_apply (full_cont H.1 n).measurable]
  have est := physical_gaussian_energy ν hR' bd 0
  rw [eq,mul_one] at est
  simp only [ν,zero_add,full_fourier H.1] at est
  have hpow := power_estimate (factor_pos D hc m).le hr hR' hρ small hk hk'
  rw [Real.rpow_sub hR',Real.rpow_two,← mul_div_assoc, mul_comm (r⁻¹^2),
    mul_div_assoc,mul_le_mul_iff_right₀ (by positivity : 0 < R^2)] at hpow
  refine est.trans ?_
  convert mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ 2*Real.exp 1*Real.pi) using 1 <;> ring

theorem gaussian_moment (H : branching μ q D c Z)
    (hq : 0 < q) (hq' : q < 1) (hd : 0 ≤ D) (hc : 0 < c) (hb : β < 2) :
    GaussianMoment μ Z β := by
  obtain ⟨p,hp,C,hC,M⟩ := uniform_gaussian μ hq hq' hd hc hb
  exact ⟨p,hp,C,hC,M Z H⟩

end ComplexWeierstrass.Noise
