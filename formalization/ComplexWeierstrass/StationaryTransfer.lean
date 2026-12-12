import ComplexWeierstrass.ChosenCount
import ComplexWeierstrass.Transcendental

/-! Transfer from stationary height estimates to both theorems.
This uses no uniformity across stationary laws. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Set Metric Filter MeasureTheory
open scoped ENNReal Topology Classical

private theorem finite_count (ms : Finset ℕ) {R : ℝ} (hR : 0 ≤ R)
    (F : ℕ → ℕ → Set ℝ) (h : ∀ m ∈ ms, ∀ e ∈ Finset.range m, volume (F m e) ≤ ENNReal.ofReal R) :
    volume (⋃ m ∈ ms, ⋃ e ∈ Finset.range m, F m e) ≤ ENNReal.ofReal ((∑ m ∈ ms, (m:ℝ))*R) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine Finset.sum_le_sum fun m hm => (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (h m hm)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

theorem stationary_transfer {b α d : ℝ} (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1)
    (hd : 0 < d) (H : StationaryHeight b (b^(-α)) d) (θ : ℕ → ℝ) :
    IntervalInput (track (curve b α θ)) (1+(1-α)*d) := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
  obtain ⟨C,hC,holder⟩ := curve_holder hb ha ha1 le_rfl
  have hb₀ := zero_lt_one.trans hb
  have gap := sub_pos.mpr ha1
  let l := b^(-α)
  let F := track (curve b α θ)
  have hF : Continuous F := continuous_id.prodMk (continuous_curve hb ha θ)
  refine of_unit_intervals hF ?_
  intro v s hs hs'
  obtain ⟨t,ht,ht'⟩ := exists_between (show max 0 ((s-1)/(1-α)) < d from
    max_lt hd ((div_lt_iff₀ gap).mpr (by linarith)))
  have ht₀ := (le_max_left _ _).trans_lt ht
  have lim := (div_lt_iff₀ gap).mp ((le_max_right _ _).trans_lt ht)
  obtain ⟨w,hw,hw'⟩ := exists_between lim
  obtain ⟨u,hu,hu'⟩ := exists_between (show s < 1+w by linarith)
  have hb' := Real.log_pos hb
  have he : -Real.log l = α*Real.log b := by
    unfold l;rw [Real.log_rpow hb₀];ring
  have eq : t*(-Real.log l)*((-Real.log l)⁻¹-(Real.log b)⁻¹) = t*(1-α) := by
    rw [he];field_simp
  obtain ⟨ms,positive,visits⟩ := paths hb hl hl' (show 0 < C+3 by positivity)
    ht₀ ht' H (hw'.trans_eq eq.symm)
  let M := ms.sup id
  let P (K : ℕ) (x : ℝ) := ∃ m ∈ ms, ∃ e ∈ Finset.range m, pathOK b l (C+3) t w θ K m e x
  let c := radius b (1+M)
  have hc : 0 < c := by unfold c radius;positivity
  refine on_good_sets hF (hs.trans hu.le) hu hc v P (visits θ v) ?_
  have counts : ∀ᶠ K : ℕ in atTop, ∀ m ∈ ms, ∀ e ∈ Finset.range m, ∀ z,
      volume {x | F x ∈ ball z (c*scale K) ∧ pathOK b l (C+3) t w θ K m e x} ≤
        ENNReal.ofReal (scale K^(1+w)) := by
    rw [Finset.eventually_all]
    intro m hm
    rw [Finset.eventually_all]
    intro e he
    have le : m ≤ M := Finset.le_sup (f:=id) hm
    exact chosen_count hb ha ha1 hC holder θ t w (positive _ hm) M e
      ((Finset.mem_range.mp he).le.trans le)
  have hscale : Tendsto scale atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)),Eventually.of_forall scale_pos⟩
  filter_upwards [counts,hscale.eventually (absorb hu' (∑ m ∈ ms, (m:ℝ)))] with K hk hK
  intro z
  let A (m e : ℕ) := {x | F x ∈ ball z (c*scale K) ∧ pathOK b l (C+3) t w θ K m e x}
  have sub : {x | F x ∈ ball z (c*scale K) ∧ P K x} ⊆ ⋃ m ∈ ms, ⋃ e ∈ Finset.range m, A m e := by
    rintro x ⟨hx,m,hm,e,he,good⟩
    exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion₂.mpr ⟨e,he,hx,good⟩⟩
  exact (measure_mono sub).trans
    ((finite_count ms (Real.rpow_nonneg (scale_pos K).le (1+w)) A (fun m hm e he => hk m hm e he z)).trans
      (ENNReal.ofReal_le_ofReal hK))

def AlgebraicStationaryInput : Prop :=
  ∀ b α : ℝ, 1 < b → IsAlgebraic ℤ b → 0 < α → α < 1 →
    StationaryHeight b (b^(-α)) (min 2 (1/α))

theorem main_of_stationary (H : AlgebraicStationaryInput) : TheoremA ∧ TheoremB := by
  apply both_iff_algebraic.mpr
  intro b α hb hba ha ha1 θ
  have he : 1+(1-α)*min 2 (1/α) = min (3-2*α) (1/α) := by
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr ha1.le),add_min]
    congr 1
    · ring
    · field_simp
      ring
  rw [← he]
  exact stationary_transfer hb ha ha1 (by positivity) (H b α hb hba ha ha1) θ

end ComplexWeierstrass.Transfer
