import ComplexWeierstrass.ResponsePacking

/-! No concentration of the derivative in a typical coarse tube under quantitative rectangle estimates. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Return
variable {h J p M C L g : ℝ} {D : ℝ → Columns} {F : ℝ → Plane} {G : Set ℝ}

theorem tube_law (md : Measurable D) (mf : Measurable F) (mg : MeasurableSet G)
    (sub : G ⊆ Icc (0:ℝ) 1) (hh : 0 < h) (hh' : h ≤ 1/2)
    (osc : ∀ x ∈ G, ∀ u ∈ Icc (0:ℝ) 1, dist u x ≤ h → dist (D u) (D x) ≤ g)
    (rect : ∀ x ∈ G, Fibres.length (tube F (F x) (2*p) (closedBall x (2*h))) ≤ ENNReal.ofReal J)
    (spread : ∀ x ∈ G, Fibres.length (D ⁻¹' ball (D x) (3*g)) ≤ ENNReal.ofReal M)
    {μ : Measure ℝ} {y : Plane} (dom : μ ≤ ENNReal.ofReal C • volume)
    (typ : ∀ᵐ x ∂μ, x ∈ G) (coarse : ∀ᵐ x ∂μ, dist (F x) y ≤ p)
    (pc : 0 ≤ C) (pj : 0 ≤ J) (cost : C*(J*M) ≤ h*L) (z : Columns) :
    μ (D ⁻¹' ball z g) ≤ ENNReal.ofReal L := by
  let A := cluster D z g (tube F y p G)
  have ma : MeasurableSet A := (mg.inter (mf measurableSet_closedBall)).inter (md measurableSet_ball)
  have le : μ (D ⁻¹' ball z g) ≤ μ A := by
    refine measure_mono_ae ?_
    filter_upwards [typ,coarse] with x hx h'
    exact fun h => ⟨⟨hx,h'⟩,h⟩
  have eq : Fibres.length A = volume A := by
    rw [Fibres.length,Measure.restrict_apply ma,inter_eq_self_of_subset_left
      (show A ⊆ Icc (0:ℝ) 1 from fun _ hx => sub hx.1.1)]
  refine le.trans ((dom A).trans ?_)
  rw [Measure.smul_apply,smul_eq_mul,← eq]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top).mp
  rw [mul_left_comm]
  refine (mul_le_mul_right (cluster_mass md mf mg sub hh hh' osc rect spread y z) _).trans ?_
  rw [← ENNReal.ofReal_mul pj,← ENNReal.ofReal_mul pc,← ENNReal.ofReal_mul hh.le]
  exact ENNReal.ofReal_le_ofReal cost

theorem tube_rates {a β t δ : ℝ} (ha : 0 < a) (haβ : a < β) (ht : t < min 2 (1/a))
    (pδ : 0 < δ) (Z : ℝ) :
    ∃ (u v e k : ℝ), δ < β*u ∧ 0 < u ∧ 0 < v ∧ v < min 2 (1/β) ∧ 0 < e ∧ 0 < k ∧
    ∀ᶠ n : ℕ in atTop, target (-Z-e) n *
      (target (u + (Z-u*a*t)-e) n * target (δ*v-e) n) ≤ target u n * target (δ*k) n := by
  have pβ := ha.trans haβ
  let d := min 2 (1/β)
  have pd : 0 < d := lt_min zero_lt_two (by positivity)
  have gap := exponent_gap ha haβ ht
  have v0 : max 0 (a*t/β) < d := max_lt pd ((div_lt_iff₀ pβ).mpr (by rwa [mul_comm d]))
  obtain ⟨v,hv,hv'⟩ := exists_between v0
  obtain ⟨pv,lv⟩ := max_lt_iff.mp hv
  have g : (δ/β)*(a*t) < δ*v := by
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_lt_mul_of_pos_left lv pδ
  have hg : ∀ᶠ u in 𝓝[>] (δ/β), u*(a*t) < δ*v :=
    (continuousWithinAt_id.mul continuousWithinAt_const).eventually (gt_mem_nhds g)
  obtain ⟨u,hu,hu'⟩ := (hg.and (show ∀ᶠ u in 𝓝[>] (δ/β), δ/β < u from self_mem_nhdsWithin)).exists
  have pu := (div_pos pδ pβ).trans hu'
  let ε := (δ*v-u*(a*t))/5
  have pe : 0 < ε := div_pos (sub_pos.mpr hu) (by norm_num)
  refine ⟨u,v,ε,ε/δ,by rw [mul_comm];exact (div_lt_iff₀ pβ).mp hu',pu,pv,hv',pe,div_pos pe pδ,?_⟩
  have H := ((Decay.goal (-Z-ε)).multiply ((Decay.goal (u+(Z-u*a*t)-ε)).multiply
    (Decay.goal (δ*v-ε)))).lt ((Decay.goal u).multiply (Decay.goal (δ*(ε/δ)))) (by
      rw [mul_div_cancel₀ _ pδ.ne'];unfold ε;nlinarith)
  exact H.mono fun _ h => h.le

end ComplexWeierstrass.Response
