import ComplexWeierstrass.ResponseTypicalCaps

/-! Positive-frequency lower bounds on ratios of consecutive masses, using only an exact exponent. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {E : ℕ → Set X} {d : ℝ}

def countGood (E : ℕ → Set X) (n : ℕ) (x : X) :=
  ∑ j ∈ Finset.range n, (E j).indicator (fun _ => (1:ℝ)) x

theorem frequent_event (me : ∀ n, MeasurableSet (E n)) (pd : 0 < d)
    (many : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, 2*d*(n:ℝ) ≤ countGood E n x) :
    ∃ᶠ n in atTop, d ≤ μ.real (E n) := by
  let G (n : ℕ) := {x | 2*d*(n:ℝ) ≤ countGood E n x}
  have large : ∀ᶠ n in atTop, 3/4 ≤ μ.real (G n) :=
    Response.large_tol (by norm_num : (3:ℝ)/4 < 1) many
  have bound (n : ℕ) : 2*d*(n:ℝ)*μ.real (G n) ≤ ∑ j ∈ Finset.range n, μ.real (E j) := by
    have hi (j : ℕ) : Integrable ((E j).indicator (fun _ => (1:ℝ))) μ :=
      (integrable_const _).indicator (me _)
    have h := mul_meas_ge_le_integral_of_nonneg
      (μ:=μ) (f:=countGood E n)
      (ae_of_all _ fun x => Finset.sum_nonneg fun j _ =>
        indicator_nonneg (fun _ _ => zero_le_one) _)
      (integrable_finsetSum _ (fun j _ => hi j)) (2*d*n)
    refine h.trans_eq ?_
    unfold countGood
    rw [integral_finsetSum _ (fun j _ => hi j)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [integral_indicator (me j),setIntegral_const,smul_eq_mul,mul_one]
  by_contra! h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hm := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop ((N:ℝ)/(d/2)))
  obtain ⟨n,hg,hn⟩ := (large.and hm).exists
  have low := (mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ 2*d*(n:ℝ))).trans (bound n)
  have high : (∑ j ∈ Finset.range n, μ.real (E j)) ≤ (n:ℝ)*d + N := by
    refine le_trans (b:=∑ j ∈ Finset.range n,
      (d + ((Finset.range N : Finset ℕ) : Set ℕ).indicator (fun _ => (1:ℝ)) j))
      (Finset.sum_le_sum ?_) ?_
    · intro j _
      by_cases hj : j < N
      · rw [indicator_of_mem (show j ∈ (↑(Finset.range N) : Set ℕ) from Finset.mem_range.mpr hj)]
        exact (measureReal_mono (subset_univ (E j))).trans (by rw [probReal_univ];linarith)
      · rw [indicator_of_notMem (show j ∉ (↑(Finset.range N) : Set ℕ) by simpa using hj),add_zero]
        exact (hN j (le_of_not_gt hj)).le
    · rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      apply add_le_add le_rfl
      simp only [Set.indicator,Finset.mem_coe,← Finset.sum_filter]
      rw [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (Finset.card_le_card
        (show (Finset.range n).filter (· ∈ Finset.range N) ⊆ Finset.range N
          from fun _ hx => (Finset.mem_filter.mp hx).2)).trans_eq (Finset.card_range N)
  have h₁ := (div_lt_iff₀ (half_pos pd)).mp hn
  nlinarith

omit [MeasurableSpace X] in
theorem frequency_of_rate {m : ℕ → ℝ} {a L : ℝ} (pL : 0 < L)
    (gap : a < L*(1-2*d))
    (pm : ∀ j, 0 < m j) (hm : Antitone m)
    (rate : Tendsto (fun n : ℕ => -Real.log (m n)/n) atTop (𝓝 a))
    {x : X} (test : ∀ j, Real.exp (-L)*m j ≤ m (j+1) → x ∈ E j) :
    ∀ᶠ n in atTop, 2*d*n ≤ countGood E n x := by
  let f (n : ℕ) := -Real.log (m n)
  have each (j : ℕ) :
      L - L*(E j).indicator (fun _ => (1:ℝ)) x ≤ f (j+1)-f j := by
    unfold f
    by_cases h : x ∈ E j
    · rw [indicator_of_mem h,mul_one,sub_self]
      exact sub_nonneg.mpr (neg_le_neg (Real.log_le_log (pm _) (hm (Nat.le_succ j))))
    rw [indicator_of_notMem h,mul_zero,sub_zero]
    have h₁ := Real.log_le_log (pm (j+1)) (le_of_not_ge (mt (test j) h))
    rw [Real.log_mul (Real.exp_pos _).ne' (pm _).ne',Real.log_exp] at h₁
    linarith
  have lim : Tendsto (fun n : ℕ => (f n-f 0)/n) atTop (𝓝 a) := by
    simp only [sub_div]
    simpa only [sub_zero] using rate.sub
      (show Tendsto (fun n : ℕ => f 0/n) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually (gt_mem_nhds gap),eventually_gt_atTop (0:ℕ)] with n h hn
  have low := Finset.sum_le_sum (s:=Finset.range n) fun i _ => each i
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum,
    Finset.sum_range_sub] at low
  have hi := (div_lt_iff₀ (show (0:ℝ) < n by positivity)).mp h
  unfold countGood
  apply (mul_le_mul_iff_right₀ pL).mp
  nlinarith

end ComplexWeierstrass.Boundary
