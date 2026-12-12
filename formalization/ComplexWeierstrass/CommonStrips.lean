import ComplexWeierstrass.StripStep

/-! Common restrictions for all projection directions, as in §3.
The sets can be taken closed in the phase-time product. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Weierstrass.GraphWindow MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

private theorem window_parameters {q : ℕ} (hq : 0 < q) {a t u : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hu : t < u) :
    ∃ d δ : ℝ, a < d ∧ 0 < δ ∧ t < ((q*a)⁻¹-(q*d)⁻¹)*(q*u*a-δ) := by
  let v := (t+u)/2
  have h₁ : t < v := by unfold v;linarith
  have h₂ : v < u := by unfold v;linarith
  have hv := ht.trans h₁
  let d := a*(2*v)/(v-t)
  have h₃ : 0 < v-t := sub_pos.mpr h₁
  have hd : a < d := (lt_div_iff₀ h₃).mpr
    (by nlinarith [mul_pos ha hv,mul_pos ha ht])
  refine ⟨d,q*(u-v)*a,hd,mul_pos (mul_pos (by positivity) (sub_pos.mpr h₂)) ha,?_⟩
  have e : ((q*a)⁻¹-(q*d)⁻¹)*(q*u*a-q*(u-v)*a) = (t+v)/2 := by
    unfold d
    field_simp
    ring
  rw [e]
  linarith

private theorem all_radii {t : ℝ} (ht : 0 < t) (n : ℕ) {S : Set ℝ}
    (hs : S ⊆ Icc (0:ℝ) 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (h : ∀ K ≥ n, r ≤ scale K → volume S ≤ ENNReal.ofReal (6*scale K^t)) :
    volume S ≤ ENNReal.ofReal (6*((scale (n+1))⁻¹)^t*r^t) := by
  let a := Real.exp (-1)
  have h₀ : 0 < a := Real.exp_pos _
  have h₁ : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨K,hK,hK'⟩ := exists_nat_pow_near_of_lt_one hr hr1 h₀ h₁
  have ha := scale_pos (n+1)
  rw [mul_assoc,← Real.mul_rpow (by positivity) hr.le]
  rcases le_or_gt n K with hn|hn
  · have hh : scale K ≤ (scale (n+1))⁻¹*r := by
      apply (le_inv_mul_iff₀ ha).mpr
      change a^(n+1)*a^K ≤ r
      rw [← pow_add]
      exact (pow_le_pow_of_le_one h₀.le h₁.le (by omega : K+1 ≤ n+1+K)).trans hK.le
    exact (h K hn hK').trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (scale_pos _).le hh ht.le) (by norm_num)))
  · have hh : 1 ≤ (scale (n+1))⁻¹*r := by
      rw [le_inv_mul_iff₀ ha,mul_one]
      exact (pow_le_pow_of_le_one h₀.le h₁.le (by omega : K+1 ≤ n+1)).trans hK.le
    refine (measure_mono hs).trans ?_
    rw [Real.volume_Icc,sub_zero]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow hh ht.le))

/-- The good sets and constants are chosen before the direction, centre,
radius and input phase. Every phase has a full-length union of sections. -/
theorem common_strips {b l t : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (ht : 0 < t) (ht1 : t < 1) :
    ∃ (E : ℕ → Set (PhaseTorus × ℝ)) (B : ℕ → ℝ),
      (∀ j, IsClosed (E j)) ∧ Monotone E ∧
      (∀ j, E j ⊆ univ ×ˢ Icc (0:ℝ) 1) ∧
      (∀ V, ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), ∃ j, (V,x) ∈ E j) ∧
      (∀ j, 0 < B j) ∧
      ∀ j V (τ : Turn) (z r : ℝ), 0 < r → r ≤ 1 →
        volume {x | (V,x) ∈ E j ∧ |circleIncrement b l (rotate V τ) x-z| ≤ r} ≤
          ENNReal.ofReal (B j*r^t) := by
  have hl₀ := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  let a := -Real.log l
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hl₀ hl')
  obtain ⟨u,hu,hu'⟩ := exists_between ht1
  obtain ⟨C,hC,H⟩ := uniform_scale_bound hb hl hl'
  obtain ⟨q,hq,f,test,mean⟩ := scalar_scores hb hl hl' (C+2) (by positivity) u (ht.trans hu) hu'
  obtain ⟨d,δ,hd,hδ,gap⟩ := window_parameters hq ha ht hu
  obtain ⟨_,_,ord,_⟩ := endpoint_limits hq ha hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp ord
  let W := windowSet b a d t q f
  let E (j : ℕ) : Set (PhaseTorus × ℝ) :=
    {p | p.2 ∈ Icc (0:ℝ) 1 ∧ ∀ K ≥ N+j, p ∈ W K}
  let B (j : ℕ) := 6*((scale (N+j+1))⁻¹)^t
  refine ⟨E,B,?_,?_,?_,?_,?_,?_⟩
  · intro j
    have e : E j = (Prod.snd ⁻¹' Icc (0:ℝ) 1) ∩ ⋂ K, ⋂ (_ : N+j ≤ K), W K := by
      ext p
      simp only [E,mem_ofPred,mem_inter_iff,mem_preimage,mem_iInter]
    rw [e]
    exact (isClosed_Icc.preimage continuous_snd).inter
      (isClosed_iInter fun K => isClosed_iInter fun _ => window_closed _ _ _ _ _ _ _)
  · intro i j hij p hp
    exact ⟨hp.1,fun K hK => hp.2 K (by omega)⟩
  · exact fun _ _ hp => ⟨mem_univ _,hp.1⟩
  · intro V
    filter_upwards [uniform_window hb ha hd hq f mean hδ gap V,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x hx hx'
    obtain ⟨n,hn⟩ := eventually_atTop.mp hx
    exact ⟨n,hx',fun K hK => hn K (by omega)⟩
  · intro j
    have := scale_pos (N+j+1)
    unfold B
    positivity
  · intro j V τ z r hr hr1
    let S := {x | (V,x) ∈ E j ∧ |circleIncrement b l (rotate V τ) x-z| ≤ r}
    have hs : S ⊆ Icc (0:ℝ) 1 := fun _ hx => hx.1.1
    apply all_radii ht (N+j) hs hr hr1
    intro K hK h
    exact strip_count hb hl hl' H hq f test (hN K (by omega)) V τ z S hs
      (fun _ hx => hx.1.2 K hK) (fun _ hx => hx.2.trans h)

end ComplexWeierstrass.Transfer
