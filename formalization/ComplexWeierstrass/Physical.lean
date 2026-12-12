import ComplexWeierstrass.TwoCoordinates
import ComplexWeierstrass.Critical

/-! Transfer from translated Haar averages to graph measures of the actual
series, for every fixed choice of phases and every real base. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Weierstrass.GraphWindow MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

local instance (b : ℝ) : MeasurableSpace (phaseGroup b) := borel _
local instance (b : ℝ) : BorelSpace (phaseGroup b) := ⟨rfl⟩

/-- A finite scale test. Both coordinates are tested on the same set of
times. The block size may depend on the target exponent and the aperture. -/
def Scores (b l s : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ u : ℝ, 0 < u → u < s →
    ∃ q : ℕ, 0 < q ∧ ∃ f : C(PhaseTorus,ℝ),
      (∀ V, volume (returns b l V (C*l^q)) ≤ ENNReal.ofReal (Real.exp (-f V)/4)) ∧
      ∀ ω : PhaseTorus, q*u*(-Real.log l) ≤ ∫ z : phaseGroup b, f (ω+z.val) ∂phaseHaar b

def scale (K : ℕ) := Real.exp (-1)^K
theorem scale_pos (K : ℕ) : 0 < scale K := by unfold scale;positivity
theorem scale_exp (K : ℕ) : scale K = Real.exp (-(K:ℝ)) := by
  unfold scale;rw [← Real.exp_nat_mul];ring_nf

private theorem scale_geometry {b l : ℝ} (hb : 1 < b) (hl : 0 < l) (hl' : l < 1)
    {q : ℕ} (hq : 0 < q) (K : ℕ) :
    let j := left q (Real.log b) K
    let m := right q (-Real.log l) K
    radius b q * scale K ≤ radius b (q*j) ∧ 2 * radius b (q*j) ≤ scale K ∧
    ∀ i ≤ m, scale K ≤ l^(q*i) := by
  have hb₀ := zero_lt_one.trans hb
  have hd := Real.log_pos hb
  have ha := neg_pos.mpr (Real.log_neg hl hl')
  let j := left q (Real.log b) K
  have bot : (K:ℝ) ≤ j*(q*Real.log b) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have top : (j:ℝ)*(q*Real.log b) ≤ K+q*Real.log b := by
    have H : (j:ℝ) ≤ (K:ℝ)/(q*Real.log b)+1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have H' := (le_div_iff₀ (by positivity : 0 < q*Real.log b)).mp
      (show (j:ℝ)-1 ≤ (K:ℝ)/(q*Real.log b) by linarith)
    linarith
  have e (i : ℕ) : (b^i)⁻¹ = Real.exp (-(i*Real.log b)) := by
    rw [← Real.log_pow,Real.exp_neg,Real.exp_log (pow_pos hb₀ _)]
  rw [scale_exp]
  refine ⟨?_,?_,?_⟩
  · unfold radius
    rw [e,e,div_mul_eq_mul_div,← Real.exp_add,Nat.cast_mul]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by unfold j at top;linarith)) (by norm_num)
  · unfold radius
    rw [e,Nat.cast_mul]
    have h : Real.exp (-(q*j*Real.log b)) ≤ Real.exp (-(K:ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    unfold j at h
    linarith [Real.exp_pos (-(K:ℝ))]
  · intro i hi
    have h : (i:ℝ) ≤ (K:ℝ)/(q*(-Real.log l)) :=
      (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
    have h' := (le_div_iff₀ (by positivity : 0 < q*(-Real.log l))).mp h
    rw [← Real.exp_log (pow_pos hl (q*i)),Real.log_pow,Nat.cast_mul]
    exact Real.exp_le_exp.mpr (by linarith)

private theorem local_mass {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) (N : ℕ)
    (bound : ∀ K ≥ N, ∀ z, ν (ball z (c*scale K)) ≤ ENNReal.ofReal ((scale K)^u)) (z : X) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (ν (ball z r)).toReal ≤ ((c*Real.exp (-1))⁻¹)^u * r^u := by
  let q := Real.exp (-1)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < c*q^N)] with r hr
  have h := (div_lt_iff₀ hc).mpr (show r < q^N*c by rw [mul_comm];exact hr.2)
  obtain ⟨k,h1,h2⟩ := exists_nat_pow_near_of_lt_one (div_pos hr.1 hc)
    (h.le.trans (pow_le_one₀ hq.le hq1.le)) hq hq1
  have hn : N ≤ k := by
    by_contra! hlt
    exact (not_lt.mpr (pow_le_pow_of_le_one hq.le hq1.le hlt)) (h1.trans h)
  have h₀ : r ≤ c*scale k := by rw [mul_comm];exact (div_le_iff₀ hc).mp h2
  have he := (measure_mono (ball_subset_ball h₀)).trans (bound k hn z)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans ?_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (scale_pos _).le _),
    ← Real.mul_rpow (by positivity) hr.1.le]
  refine Real.rpow_le_rpow (scale_pos _).le ((le_inv_mul_iff₀ (mul_pos hc hq)).mpr ?_) hu
  rw [pow_succ,lt_div_iff₀ hc] at h1
  change c*q*q^k ≤ r
  linarith

private theorem on_good_sets {F : ℝ → ℝ × ℂ} (hF : Continuous F)
    {t u c : ℝ} (hu : 0 ≤ u) (htu : t < u) (hc : 0 < c) (v : ℝ)
    (P : ℕ → ℝ → Prop)
    (freq : ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ᶠ K in atTop, P K x)
    (control : ∀ᶠ K in atTop, ∀ z, volume {x | F x ∈ ball z (c*scale K) ∧ P K x} ≤
      ENNReal.ofReal ((scale K)^u)) :
    ∀ᵐ z ∂(volume.restrict (Ioc v (v+1))).map F, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (((volume.restrict (Ioc v (v+1))).map F) (ball z r)).toReal ≤ r^t := by
  let μ : Measure ℝ := volume.restrict (Ioc v (v+1))
  let : IsFiniteMeasure μ := ⟨by
    unfold μ;rw [Measure.restrict_apply_univ];exact (isBounded_Ioc _ _).measure_lt_top⟩
  let ν := μ.map F
  let G (N : ℕ) := {x | ∀ K ≥ N, P K x}
  have full : ∀ᵐ x ∂μ, x ∈ ⋃ n, G n := by
    filter_upwards [freq] with x hx
    exact mem_iUnion.mpr (eventually_atTop.mp hx)
  have dom : ν ≤ Measure.sum (fun i => (μ.restrict (G i)).map F) := by
    have le : μ ≤ Measure.sum (fun i => μ.restrict (G i)) :=
      (Measure.restrict_eq_self_of_ae_mem full).symm.le.trans Measure.restrict_iUnion_le
    simpa only [Measure.map_sum hF.measurable.aemeasurable] using Measure.map_mono le hF.measurable
  apply ae_mono dom
  apply Measure.ae_sum_iff.mpr
  intro i
  let σ := (μ.restrict (G i)).map F
  obtain ⟨N,hN⟩ := eventually_atTop.mp control
  have bound (K : ℕ) (hK : max N i ≤ K) (z : ℝ × ℂ) :
      σ (ball z (c*scale K)) ≤ ENNReal.ofReal ((scale K)^u) := by
    unfold σ
    rw [Measure.map_apply hF.measurable measurableSet_ball,
      Measure.restrict_apply (hF.measurable measurableSet_ball)]
    refine (Measure.restrict_le_self _).trans ((measure_mono ?_).trans (hN K (le_of_max_le_left hK) z))
    exact fun _ hx => ⟨hx.1,hx.2 K (le_of_max_le_right hK)⟩
  filter_upwards [local_compare ν σ] with z hz
  obtain ⟨B,hB,H⟩ := hz
  filter_upwards [H,(scale_zero (by norm_num : (0:ℝ) < 2)).eventually
      (local_mass σ hu hc _ bound z), absorb htu (B*((c*Real.exp (-1))⁻¹)^u*2^u),
      self_mem_nhdsWithin] with r hr h h' hp
  refine hr.trans ((mul_le_mul_of_nonneg_left h hB.le).trans (le_trans ?_ h'))
  rw [Real.mul_rpow (by norm_num) (show 0 ≤ r from le_of_lt hp)]
  exact le_of_eq (by ring)


private theorem window {b α : ℝ} (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1)
    (θ : ℕ → ℝ) (v : ℝ) {u t : ℝ} (ht : t < u*(1-α)) {q : ℕ} (hq : 0 < q)
    (f : C(PhaseTorus,ℝ))
    (hf : ∀ ω : PhaseTorus, q*u*(-Real.log (b^(-α))) ≤
      ∫ z : phaseGroup b, f (ω+z.val) ∂phaseHaar b) :
    ∀ᵐ x ∂volume.restrict (Ioc v (v+1)), ∀ᶠ K : ℕ in atTop,
      K*t ≤ ∑ j ∈ Finset.Ico (left q (Real.log b) K) (right q (-Real.log (b^(-α))) K),
        f (state b θ (q*j) x) := by
  let l := b^(-α)
  have he : -Real.log l = α*Real.log b := by
    unfold l;rw [Real.log_rpow (zero_lt_one.trans hb)];ring
  have hd := Real.log_pos hb
  have ha' : 0 < -Real.log l := he.symm ▸ (mul_pos ha hd)
  have had : -Real.log l < Real.log b := by rw [he];nlinarith
  have eq : ((q*(-Real.log l))⁻¹-(q*Real.log b)⁻¹)*(q*u*(-Real.log l)) = u*(1-α) := by
    rw [he]
    field_simp
  filter_upwards [physical_window_floor hb (extend θ) hq ha' had v f _ hf] with x hx
  filter_upwards [hx (u*(1-α)-t) (sub_pos.mpr ht),eventually_gt_atTop 0] with K h hk
  rw [eq,sub_sub_cancel] at h
  rw [mul_comm]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hk)).mp h

private theorem from_test {b α : ℝ} (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1)
    (θ : ℕ → ℝ) (v : ℝ) {C : ℝ} (hC : 0 < C)
    (holder : ∀ (θ : ℕ → ℝ) (x y : ℝ), |x-y| ≤ 1 →
      ‖curve b α θ x - curve b α θ y‖ ≤ C*|x-y|^α)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s < 1+u*(1-α)) {q : ℕ} (hq : 0 < q)
    (f : C(PhaseTorus,ℝ))
    (test : ∀ V, volume (returns b (b^(-α)) V ((C+3)*(b^(-α))^q)) ≤
      ENNReal.ofReal (Real.exp (-f V)/4))
    (hf : ∀ ω : PhaseTorus, q*u*(-Real.log (b^(-α))) ≤
      ∫ z : phaseGroup b, f (ω+z.val) ∂phaseHaar b) :
    let ν := (volume.restrict (Ioc v (v+1))).map (track (curve b α θ))
    ∀ᵐ z ∂ν, ∀ᶠ r : ℝ in 𝓝[>] 0, (ν (ball z r)).toReal ≤ r^s := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
  let l := b^(-α)
  have hb₀ := zero_lt_one.trans hb
  have hl₀ : 0 < l := (inv_pos.mpr hb₀).trans hl
  have hd := Real.log_pos hb
  have ha' := neg_pos.mpr (Real.log_neg hl₀ hl')
  have had : -Real.log l < Real.log b := by
    have := Real.log_lt_log (inv_pos.mpr hb₀) hl
    rw [Real.log_inv] at this
    unfold l;linarith
  obtain ⟨t,hst,ht⟩ := exists_between hsu
  let F := track (curve b α θ)
  have hF : Continuous F := continuous_id.prodMk (continuous_curve hb ha θ)
  let R (i : ℕ) := radius b (q*i)
  let cost (i : ℕ) (x : ℝ) := f (state b θ (q*i) x)
  let L := left q (Real.log b)
  let M := right q (-Real.log l)
  let P (K : ℕ) (x : ℝ) := K*(t-1) ≤ ∑ j ∈ Finset.Ico (L K) (M K), cost j x
  have hc : 0 < radius b q := by unfold radius;positivity
  refine on_good_sets hF (hs.trans hst.le) hst hc v P
    (window hb ha ha1 θ v (by linarith : t-1 < u*(1-α)) hq f hf) ?_
  obtain ⟨hL,_,hLM,_⟩ := endpoint_limits hq ha' had
  obtain ⟨N,hN⟩ := eventually_atTop.mp (step_bound hb ha ha1 hC holder q)
  filter_upwards [hLM,hL.eventually (eventually_ge_atTop N)] with K hk hk'
  intro z
  let r := radius b q * scale K
  let S := {x | F x ∈ ball z r ∧ P K x}
  have ord : L K < M K := hk
  have eq : L K + (M K-L K) = M K := Nat.add_sub_of_le ord.le
  obtain ⟨rad,small,vert⟩ := scale_geometry hb hl₀ hl' hq K
  change r ≤ R (L K) at rad
  change 2*R (L K) ≤ scale K at small
  have win : S ⊆ ball z.1 (R (L K)) := by
    intro x hx
    have hx' := mem_ball.mp hx.1
    rw [Prod.dist_eq] at hx'
    exact mem_ball.mpr ((max_lt_iff.mp hx').1.trans_le rad)
  have cnt := count R (fun i => by unfold R radius;positivity) cost S (L K) (M K-L K)
    (K*(t-1)) z.1 win
  rw [eq] at cnt
  have steps : ∀ i ∈ Finset.Ico (L K) (M K), ∀ A ⊆ S, ∀ a, A ⊆ ball a (R i) →
      ∀ x ∈ A, volume (wide A (R (i+1))) ≤ ENNReal.ofReal (R i * Real.exp (-cost i x)) := by
    intro i hi A hA a hw x hx
    obtain ⟨hi,hi'⟩ := Finset.mem_Ico.mp hi
    have hn : N ≤ q*i := (show N ≤ L K from hk').trans (hi.trans (Nat.le_mul_of_pos_left i hq))
    have close (x : ℝ) (h : x ∈ A) : dist (curve b α θ x) z.2 < r := by
      have hh := mem_ball.mp (hA h).1
      rw [Prod.dist_eq] at hh
      exact (max_lt_iff.mp hh).2
    have hh := vert (i+1) hi'
    rw [Nat.mul_succ] at hh
    have near : ∀ x ∈ A, ∀ y ∈ A, dist (curve b α θ y) (curve b α θ x) ≤ 2*l^(q*i+q) := by
      intro x hx y hy
      linarith [close x hx,close y hy,dist_triangle_right (curve b α θ y)
        (curve b α θ x) z.2,scale_pos K]
    have he := hN _ hn θ A a hw near x hx
    unfold R radius
    rw [Nat.mul_succ]
    refine he.trans ((mul_le_mul_right (test _) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold cost
    congr 1
    ring
  refine (cnt steps (fun _ hx => hx.2)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_right small (Real.exp_pos _).le).trans_eq ?_
  rw [scale_exp,← Real.exp_add,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 1
  ring


theorem transfer {b α d : ℝ} (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1)
    (hd : 0 < d) (H : Scores b (b^(-α)) d) (θ : ℕ → ℝ) :
    IntervalInput (track (curve b α θ)) (1+(1-α)*d) := by
  obtain ⟨C,hC,holder⟩ := curve_holder hb ha ha1 le_rfl
  refine of_unit_intervals (continuous_id.prodMk (continuous_curve hb ha θ)) ?_
  intro v t ht ht'
  have gap : 0 < 1-α := sub_pos.mpr ha1
  obtain ⟨u,hu,hu'⟩ := exists_between (show max 0 ((t-1)/(1-α)) < d from
    max_lt hd ((div_lt_iff₀ gap).mpr (by linarith)))
  have ht'' := (div_lt_iff₀ gap).mp ((le_max_right _ _).trans_lt hu)
  obtain ⟨q,hq,f,test,mean⟩ := H (C+3) (by positivity) u ((le_max_left _ _).trans_lt hu) hu'
  exact from_test hb ha ha1 θ v hC holder ht (by linarith : t < 1+u*(1-α)) hq f test mean

def ScoreInput : Prop :=
  ∀ b α : ℝ, 1 < b → 0 < α → α < 1 → Scores b (b^(-α)) (min 2 (1/α))

theorem rough_graph (H : ScoreInput) : RoughGraphInput := by
  intro b α hb ha ha1 θ
  have he : 1+(1-α)*min 2 (1/α) = min (3-2*α) (1/α) := by
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr ha1.le),add_min]
    congr 1
    · ring
    · field_simp
      ring
  rw [← he]
  exact transfer hb ha ha1 (by positivity) (H b α hb ha ha1) θ

end ComplexWeierstrass.Transfer
