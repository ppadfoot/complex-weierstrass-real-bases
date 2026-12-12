import Weierstrass.CriticalOccupation
import Weierstrass.PhaseAverages

/-! Occupation along physical phases at the critical exponent. Taking the
maximum over possible first hits lets the incoming slope depend on x. -/
noncomputable section
namespace ComplexWeierstrass.Critical
open Weierstrass Weierstrass.CriticalRay MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

local instance (H : AddSubgroup PhaseTorus) : MeasurableSpace H := borel _
local instance (H : AddSubgroup PhaseTorus) : BorelSpace H := ⟨rfl⟩

private def drift (V : PhaseTorus) (j : ℕ) :=
  cosineDrift 0 (fun _ => 1) V j

private def score (D : ℝ) (L i : ℕ) (V : PhaseTorus) : ℝ :=
  ∑ j ∈ Finset.range L, max 0 (min 1 (2*D+1 - |drift V j - drift V i|))

private def probe (D : ℝ) {L : ℕ} (h : 0 < L) (V : PhaseTorus) : ℝ :=
  (Finset.range L).sup' (Finset.nonempty_range_iff.mpr h.ne') (fun i => score D L i V)

private theorem continuous_probe (D : ℝ) {L : ℕ} (h : 0 < L) :
    Continuous (probe D h) := by
  have hc (j : ℕ) : Continuous (fun V => drift V j) := continuous_cosineDrift _ _ _
  have hs (i : ℕ) : Continuous (score D L i) :=
    continuous_finsetSum _ fun j _ => continuous_const.max (continuous_const.min
      (continuous_const.sub ((hc j).sub (hc i)).abs))
  have eq : probe D h = (Finset.range L).sup' (Finset.nonempty_range_iff.mpr h.ne') (score D L) := by
    funext V
    simp only [probe, Finset.sup'_apply]
  rw [eq]
  exact
    (Continuous.finset_sup' (f := score D L) (Finset.nonempty_range_iff.mpr h.ne')
      (fun i _ => hs i))

private theorem probe_le (D : ℝ) {L : ℕ} (h : 0 < L) (V : PhaseTorus) :
    probe D h V ≤ L := by
  refine Finset.sup'_le _ _ (fun i _ => ?_)
  exact (Finset.sum_le_sum (s := Finset.range L) (g := fun _ => (1:ℝ))
    (fun j _ => max_le zero_le_one (min_le_left _ _))).trans_eq (by simp)

private theorem hits_le (D : ℝ) {L : ℕ} (h : 0 < L) (V : PhaseTorus) (t : ℝ) :
    (∑ j ∈ Finset.range L, if |drift V j - t| ≤ D then (1:ℝ) else 0) ≤ probe D h V := by
  by_cases hh : ∃ i ∈ Finset.range L, |drift V i - t| ≤ D
  · obtain ⟨i,hi,hit⟩ := hh
    refine le_trans ?_ (Finset.le_sup' (fun k => score D L k V) hi)
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · apply le_max_of_le_right
      refine le_min le_rfl ?_
      have := abs_sub_le (drift V j) t (drift V i)
      rw [abs_sub_comm t] at this
      linarith
    · exact le_max_left _ _
  · refine le_trans ?_ (Finset.le_sup' (fun k => score D L k V) (Finset.mem_range.mpr h))
    refine Finset.sum_le_sum fun j hj => ?_
    rw [if_neg (fun H => hh ⟨j,hj,H⟩)]
    exact le_max_left _ _

private theorem score_le (D : ℝ) (L i : ℕ) (ω V : PhaseTorus) :
    score D L i (ω+V) ≤ valueCount (Finset.Ico (0:ℤ) (0+L))
      (cosineDrift ω (fun _ => 1) V) (2*D+1) (drift (ω+V) i) := by
  let p (j : ℕ) := |drift (ω+V) j - drift (ω+V) i| ≤ 2*D+1
  have hs : score D L i (ω+V) ≤ ∑ j ∈ Finset.range L, if p j then (1:ℝ) else 0 := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · exact max_le zero_le_one (min_le_left _ _)
    · exact max_le le_rfl ((min_le_right _ _).trans (sub_nonpos.mpr (le_of_not_ge hj)))
  rw [Finset.sum_boole] at hs
  refine hs.trans (Nat.cast_le.mpr ?_)
  refine Finset.card_le_card_of_injOn (fun j : ℕ => (j:ℤ)) ?_ ?_
  · intro j hj
    obtain ⟨hj,hp⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by dsimp; omega),
      by simpa [p, drift, cosineDrift] using hp⟩
  · exact fun _ _ _ _ eq => Int.ofNat_injective eq

private theorem occupation {b : ℝ} (hb : 1 < b) (D ε : ℝ) (he : 0 < ε)
    (H : AddSubgroup PhaseTorus) (eq : complexPhaseGroup (b:ℂ) = H)
    (μ : Measure H) [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ] :
    ∃ N : ℕ, ∀ L ≥ N, ∀ ω : PhaseTorus, μ {z | ∃ t, ε*(L:ℝ) ≤
      valueCount (Finset.Ico (0:ℤ) (0+L)) (cosineDrift ω (fun _ => 1) z.val) (2*D+1) t}
        ≤ ENNReal.ofReal ε := by
  subst H
  have hb' : 1 < ‖(b:ℂ)‖ := by
    simpa [Complex.norm_real,Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hb)] using hb
  obtain ⟨N,hN⟩ := critical_drift_occupation hb' μ zero_lt_one 0 (2*D+1) ε ε he he
  exact ⟨N, fun L hL ω => hN L hL ω (fun _ => 1) ⟨by simp, by intros; simp⟩ 0⟩

private theorem mean_probe {b : ℝ} (hb : 1 < b) (D ε : ℝ) (he : 0 < ε) :
    ∃ L : ℕ, ∃ h : 0 < L, ∀ ω : PhaseTorus,
      (∫ z : phaseGroup b, probe D h (ω+z.val) ∂phaseHaar b) ≤ 2*ε*L := by
  let : IsProbabilityMeasure (phaseHaar b) := ⟨phaseHaar_univ b⟩
  let : Measure.IsAddLeftInvariant (phaseHaar b) := by unfold phaseHaar; infer_instance
  obtain ⟨N,hN⟩ := occupation hb D ε he _ (complexPhaseGroup_ofReal b) (phaseHaar b)
  let L := N+1
  have h : 0 < L := Nat.succ_pos _
  refine ⟨L,h,fun ω => ?_⟩
  let μ := phaseHaar b
  let A := {z : phaseGroup b | ∃ t, ε*(L:ℝ) ≤
      valueCount (Finset.Ico (0:ℤ) (0+L)) (cosineDrift ω (fun _ => 1) z.val) (2*D+1) t}
  let E := toMeasurable μ A
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have small : μ.real E ≤ ε := by
    rw [Measure.real, measure_toMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN L (Nat.le_succ _) ω)).trans_eq
      (ENNReal.toReal_ofReal he.le)
  have hc : Continuous (fun z : phaseGroup b => probe D h (ω+z.val)) :=
    (continuous_probe D h).comp (continuous_const.add continuous_subtype_val)
  have hi : Integrable (E.indicator (fun _ => (L:ℝ))) μ := (integrable_const _).indicator hE
  have hpt : (fun z : phaseGroup b => probe D h (ω+z.val)) ≤
      (fun _ => ε*(L:ℝ)) + E.indicator (fun _ => (L:ℝ)) := by
    intro z
    simp only [Pi.add_apply]
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
      exact (probe_le _ _ _).trans (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_notMem hz, add_zero]
    refine Finset.sup'_le _ _ (fun i _ => (score_le _ _ _ _ _).trans ?_)
    exact le_of_not_ge (fun ht => hz (subset_toMeasurable μ A ⟨_,ht⟩))
  have hi' := integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const _).add hi) hpt
  simp only [Pi.add_apply] at hi'
  rw [integral_add (integrable_const _) hi, integral_const, integral_indicator hE,
    setIntegral_const] at hi'
  simp only [probReal_univ, smul_eq_mul] at hi'
  exact hi'.trans (by nlinarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) L)])


def partialSlope (b : ℝ) (θ : ℕ → ℝ) (x : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, -(2*Real.pi)^2 * Real.cos (2*Real.pi*(b^j*x+θ j))

private def shiftPhase (θ : ℕ → ℝ) (L k : ℕ) : PhaseTorus :=
  fun i => ↑(θ (k*L + i.toNat))

private theorem drift_shift (b : ℝ) (θ : ℕ → ℝ) (x : ℝ) (L k i : ℕ) :
    drift (shiftPhase θ L k + phaseOrbit b ((b^L)^k*x)) i =
      partialSlope b θ x (k*L+i) - partialSlope b θ x (k*L) := by
  induction i with
  | zero => simp [drift,cosineDrift,driftPrimitive]
  | succ i ih =>
    let V := shiftPhase θ L k + phaseOrbit b ((b^L)^k*x)
    have E : drift V (i+1) - drift V i =
        -(2*Real.pi)^2 * Real.cos (2*Real.pi*(b^(k*L+i)*x+θ (k*L+i))) := by
      unfold drift cosineDrift
      rw [driftPrimitive_sub (by omega)]
      have hs : Finset.Ico (i:ℤ) ((i+1:ℕ):ℤ) = {(i:ℤ)} := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hs, Finset.sum_singleton, one_mul,zero_add]
      change _ * angleCos (↑(θ (k*L+(i:ℤ).toNat)) + ↑(b^(i:ℤ)*((b^L)^k*x))) = _
      rw [← AddCircle.coe_add, angleCos_coe, Int.toNat_natCast, zpow_natCast,
        pow_add, Nat.mul_comm k L, pow_mul]
      ring_nf
    change drift V i = _ at ih
    change drift V (i+1) = _
    rw [← Nat.add_assoc,partialSlope, Finset.sum_range_succ]
    unfold partialSlope at ih
    unfold partialSlope
    linarith

private theorem count_sum (P : ℕ → ℝ → Prop) [∀ i x, Decidable (P i x)]
    (x : ℝ) (l J : ℕ) :
    (countBad P l J x : ℝ) =
      ∑ i ∈ Finset.range J, if P (l+i) x then (1:ℝ) else 0 := by
  induction J generalizing l with
  | zero => simp [countBad]
  | succ J ih =>
    rw [countBad, Nat.cast_add, ih, Finset.sum_range_succ']
    simp [add_comm,add_left_comm]

private theorem blocks (b : ℝ) (θ : ℕ → ℝ) (x D : ℝ) {L : ℕ} (h : 0 < L) (n : ℕ) :
    (countBad (fun i y => |partialSlope b θ y i| ≤ D) 0 (n*L) x : ℝ) ≤
      ∑ k ∈ Finset.range n, probe D h (shiftPhase θ L k + phaseOrbit b ((b^L)^k*x)) := by
  rw [count_sum]
  simp only [zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ]
    refine add_le_add ih ?_
    have H := hits_le D h (shiftPhase θ L n + phaseOrbit b ((b^L)^n*x))
      (-partialSlope b θ x (n*L))
    simpa only [drift_shift, sub_neg_eq_add,sub_add_cancel] using H


private theorem window {b g : ℝ} (hg : 1 < g) (ψ : ℕ → PhaseTorus) {p : ℕ}
    (hp : 0 < p) (v : ℝ) (f : PhaseTorus → ℝ) (hf : Continuous f)
    (ε : ℝ) (he : 0 < ε) (A : ℝ)
    (mean : ∀ ω : PhaseTorus, (∫ z : phaseGroup b, f (ω+z.val) ∂phaseHaar b) ≤ A) :
    ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ Finset.Ico n (n+n*p), f (ψ j + phaseOrbit b (g^j*x)) ≤
        (n:ℝ)*p*(ε+A) := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)/((n+n*p-n:ℕ):ℝ)) atTop (𝓝 (1/(p:ℝ))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.add_sub_cancel_left, Nat.cast_mul]
    field_simp
  have hd : Tendsto (fun n : ℕ => ((n+n*p:ℕ):ℝ)/((n+n*p-n:ℕ):ℝ))
      atTop (𝓝 ((1+(p:ℝ))/p)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.add_sub_cancel_left]
    push_cast
    field_simp
  have h := phase_window_haar_comparison b g hg ψ (fun n => n) (fun n => n+n*p)
    tendsto_id (tendsto_atTop_mono (fun n => Nat.le_add_right n (n*p)) tendsto_id)
    (Eventually.of_forall fun n => Nat.le_add_right _ _) ha hd v
  let F : C(PhaseTorus,ℂ) := ⟨fun z => (f z:ℂ),Complex.continuous_ofReal.comp hf⟩
  filter_upwards [h] with x hx
  filter_upwards [(Metric.tendsto_nhds.mp (hx F) ε he), eventually_gt_atTop 0] with n hn hn'
  let X (j : ℕ) := f (ψ j + phaseOrbit b (g^j*x))
  let Y (j : ℕ) := ∫ z : phaseGroup b, f (ψ j+z.val) ∂phaseHaar b
  simp only [dist_zero_right,Nat.add_sub_cancel_left,F, ContinuousMap.coe_mk,
    integral_complex_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_sum] at hn
  have small : ((∑ j ∈ Finset.Ico n (n+n*p), (X j - Y j)) : ℝ) < ε*((n:ℝ)*p) := by
    rw [← div_lt_iff₀ (by positivity), div_eq_inv_mul]
    apply lt_of_le_of_lt (le_abs_self _)
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast at hn ⊢
    exact hn
  have upper : ∑ j ∈ Finset.Ico n (n+n*p), Y j ≤ (n:ℝ)*p*A := by
    refine (Finset.sum_le_sum (g := fun _ => A) (fun j _ => mean (ψ j))).trans_eq ?_
    simp [Nat.card_Ico]
  rw [Finset.sum_sub_distrib] at small
  change (∑ j ∈ Finset.Ico n (n+n*p), X j) ≤ _
  linarith

/-- Only geometric scales along a fixed arithmetic progression are required
for the dimension bound. No uniformity of the exceptional set in θ is used. -/
theorem sparse {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ) (v D δ : ℝ) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ᶠ n : ℕ in atTop,
      (countBad (fun i y => |partialSlope b θ y i| ≤ D) 0 (n*M) x : ℝ) ≤ δ*((n*M:ℕ):ℝ) := by
  let ε := δ/4
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨L,hL,hmean⟩ := mean_probe hb D ε he
  obtain ⟨p,hp⟩ := exists_nat_gt (1/ε)
  have hp0 : 0 < p := by exact_mod_cast (show (0:ℝ) < p from (by positivity : 0 < 1/ε).trans hp)
  have pe := (div_lt_iff₀ he).mp hp
  refine ⟨(1+p)*L,by positivity,?_⟩
  have H := window (one_lt_pow₀ hb hL.ne') (shiftPhase θ L) hp0 v (probe D hL)
    (continuous_probe D hL) (ε*L) (by positivity) _ hmean
  filter_upwards [H] with x hx
  filter_upwards [hx] with n hn
  rw [← mul_assoc, mul_add n 1 p, mul_one]
  refine (blocks b θ x D hL (n+n*p)).trans ?_
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right n (n*p))]
  refine (add_le_add (Finset.sum_le_sum (g := fun _ => (L:ℝ))
    (fun j _ => probe_le _ _ _)) hn).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  change _ ≤ δ * _
  have bound := mul_le_mul_of_nonneg_right pe.le (show 0 ≤ (n:ℝ)*L by positivity)
  unfold ε at *
  linarith [show 0 ≤ δ*n*L by positivity]

end ComplexWeierstrass.Critical
