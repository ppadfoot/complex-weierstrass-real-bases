import ComplexWeierstrass.PairSaving

/-! Simultaneous choices of the restriction exponent and the strictly
improved collision exponent. The time marginal need only have positive
lower dimension. -/
noncomputable section
namespace ComplexWeierstrass.Shear
open Weierstrass.StripProof MeasureTheory Set Noise
open scoped ENNReal Topology

structure Rates (p : ℕ) (β t h : ℝ) where
  δ : ℝ
  γ : ℝ
  τ : ℝ
  s : ℝ
  δpos : 0 < δ
  δsmall : δ < 1
  γpos : 0 < γ
  τpos : 0 ≤ τ
  τsmall : τ < t ∨ (τ = 0 ∧ t = 0)
  strict : t < s
  near : s ≤ τ + δ*h
  mid : s ≤ τ + γ
  far : s ≤ (1-δ)*β - γ*p

variable {p : ℕ} {β t h R B C : ℝ}

theorem rates (ht : 0 ≤ t) (hb : t < β) (hh : 0 < h) (p : ℕ) :
    Nonempty (Rates p β t h) := by
  have hb' := ht.trans_lt hb
  obtain ⟨δ,hd,hd'⟩ := exists_between (div_pos (sub_pos.mpr hb) hb')
  have de := (lt_div_iff₀ hb').mp hd'
  have du : δ < 1 := (mul_lt_mul_iff_left₀ hb').mp (by linarith)
  have he : 0 < (1-δ)*β-t := by linarith
  obtain ⟨γ,hg,hg'⟩ := exists_between (div_pos he (by positivity : 0 < (p:ℝ)+1))
  have ge := (lt_div_iff₀ (by positivity : 0 < (p:ℝ)+1)).mp hg'
  let ε := min γ (δ*h)/2
  have pos : 0 < ε := by unfold ε;positivity
  have le : 2*ε ≤ γ := by unfold ε;linarith [min_le_left γ (δ*h)]
  have le' : 2*ε ≤ δ*h := by unfold ε;linarith [min_le_right γ (δ*h)]
  refine ⟨⟨δ,γ,max (t-ε) 0,t+ε,hd,du,hg,le_max_right _ _,?_,by linarith,?_,?_,?_⟩⟩
  · rcases ht.eq_or_lt with ht|ht
    · exact Or.inr ⟨max_eq_right (by linarith),ht.symm⟩
    · exact Or.inl (max_lt (by linarith) ht)
  · linarith [le_max_left (t-ε) 0]
  · linarith [le_max_left (t-ε) 0]
  · linarith

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [SecondCountableTopology X] {ω : Measure X} [IsProbabilityMeasure ω]
    {Z : X → Plane} {μ ν : Measure Plane} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def MomentAt (ω : Measure X) (Z : X → Plane) (β : ℝ) (p : ℕ) (C : ℝ) :=
  ∀ R : ℝ, 1 ≤ R → ∫ v, ‖Noise.spectrum ω Z (R • v)‖^p ∂gaussian ≤ C / R^β

def cost (B : ℝ) := Real.exp 1 * Real.pi * B

theorem near_rate (hZ : Continuous Z) (hR : 1 ≤ R)
    (r : Rates p β t h) (h₁ : bound μ R (B*R^(-r.τ))) (h₂ : bound ν R (B*R^(-r.τ))) (d : ℝ) :
    pair ω Z μ ν d R ≤ cost B * R^(-r.τ) := by
  refine (near_estimate hZ (zero_lt_one.trans_le hR) h₁ h₂ d).trans_eq ?_
  unfold cost;ring

theorem far_rate (hZ : Continuous Z) (hR : 1 ≤ R)
    (r : Rates p β t h) (hb : 0 < β) (hB : 0 < B) (hC : 0 < C)
    (M : MomentAt ω Z β p C) (h₁ : bound μ R (B*R^(-r.τ))) (h₂ : bound ν R (B*R^(-r.τ)))
    {d : ℝ} (hd : R^(-r.δ) ≤ |d|) :
    pair ω Z μ ν d R ≤ (cost B + C) * R^(-r.s) := by
  have hR' := zero_lt_one.trans_le hR
  have hs : R^(1-r.δ) ≤ |d| * R := by
    rw [sub_eq_add_neg,Real.rpow_add hR',Real.rpow_one,mul_comm]
    exact mul_le_mul_of_nonneg_right hd hR'.le
  have pos : 1 ≤ |d| * R := (Real.one_le_rpow hR (sub_nonneg.mpr r.δsmall.le)).trans hs
  have he := far_estimate hZ hR' h₁ h₂ (T:=R^r.γ) (by positivity) (M _ pos)
  refine he.trans ?_
  rw [add_mul]
  apply add_le_add
  · have eq : 1 / R^r.γ * (Real.exp 1 * Real.pi * (B * R^(-r.τ))) =
        cost B * R^(-(r.τ+r.γ)) := by
      rw [neg_add,Real.rpow_add hR',Real.rpow_neg hR'.le r.γ]
      unfold cost;ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg r.mid))
      (by unfold cost;positivity)
  · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC.le (by positivity)
      (Real.rpow_le_rpow (by positivity) hs hb.le)) (by positivity : 0 ≤ (R^r.γ)^p)).trans ?_
    have eq : (R^r.γ)^p * (C / (R^(1-r.δ))^β) = C * R^(-((1-r.δ)*β - r.γ*p)) := by
      rw [neg_sub, Real.rpow_sub hR' (r.γ*p) ((1-r.δ)*β),Real.rpow_mul_natCast hR'.le,
        Real.rpow_mul hR'.le]
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg r.far)) hC.le

end ComplexWeierstrass.Shear
