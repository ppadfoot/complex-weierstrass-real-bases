import ComplexWeierstrass.ResponseTypical

/-! At a putative dimension drop, actual ordinary times in a coarse tube carry well-separated derivative columns. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Return
variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {β a t δ v e H : ℝ}

def tests (F : ℝ → Plane) (D : ℝ → Columns) (p h g J M L : ℝ) :=
  {x ∈ Icc (0:ℝ) 1 | Fibres.length (tube F (F x) (2*p) (closedBall x (2*h))) ≤ ENNReal.ofReal J ∧
    Fibres.length (D ⁻¹' ball (D x) (3*g)) ≤ ENNReal.ofReal M ∧
    L ≤ (Fibres.length.map F).real (closedBall (F x) (p/2))}

theorem tests_meas {F : ℝ → Plane} {D : ℝ → Columns} (mf : Measurable F) (md : Measurable D)
    (p h g J M L : ℝ) : MeasurableSet (tests F D p h g J M L) := by
  let A (p : ℝ) := {u : ℝ × ℝ | dist (F u.2) (F u.1) ≤ p}
  have ma (u : ℝ) : MeasurableSet (A u) := measurableSet_le
    ((mf.comp measurable_snd).dist (mf.comp measurable_fst)) measurable_const
  have mb : MeasurableSet {u : ℝ × ℝ | dist (D u.2) (D u.1) < 3*g} :=
    measurableSet_lt ((md.comp measurable_snd).dist (md.comp measurable_fst)) measurable_const
  have mc : MeasurableSet {u : ℝ × ℝ | dist u.2 u.1 ≤ 2*h} :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  unfold tests
  simp_rw [Measure.real_def,Measure.map_apply mf measurableSet_closedBall]
  exact measurableSet_Icc.inter ((measurableSet_le (measurable_measure_prodMk_left
    (mc.inter (ma (2*p)))) measurable_const).inter
    ((measurableSet_le (measurable_measure_prodMk_left mb) measurable_const).inter
      (measurableSet_le measurable_const (measurable_measure_prodMk_left (ma (p/2))).ennreal_toReal)))

def goodTimes (b a : ℝ) (V : PhaseTorus) (c : ℂ) (t H δ v e : ℝ) (n : ℕ) :=
  tests (planar b (b^(-a)) V) (columns b (b^(-a)) V c) (target H n) ((b^n)⁻¹) (target δ n)
    (target (Real.log b+t*(H-a*Real.log b)-e) n) (target (δ*v-e) n) (target (H*t+e/2) n)

theorem large_times (hb : 1 < b) (ha : 0 < a) (ha' : a < 1)
    (hβ : 0 < β) (hβ' : β < 1) (amp : b^(-a)*‖c‖ = b^(-β))
    (input : ∀ θ, IntervalInput (track (curve b β θ)) (min (3-2*β) (1/β)))
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (ht : t = exponent P b (b^(-a))) (pe : 0 < e) (pH : a*Real.log b < H)
    (pδ : 0 < δ) (pv : 0 < v) (hv : v < min 2 (1/β)) :
    ∀ᵐ V ∂P, ∀ᶠ n in atTop, 31/32 ≤ volume.real (goodTimes b a V c t H δ v e n) := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha'
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have p := (mul_pos ha (Real.log_pos hb)).trans pH
  have dl := Past.height_decay hb hl hl' erg inv ((Decay.goal H).div_const
    (by norm_num : (0:ℝ) < 2)) p Fibres.length le_rfl Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [rect_test hb ha ha' erg inv ht pe pH,dl] with V hr hL
  have good : ∀ᵐ x ∂Fibres.length, ∀ᶠ n in atTop, x ∈ goodTimes b a V c t H δ v e n := by
    filter_upwards [hr,column_test hb pl hβ hβ' amp input pδ pv hv pe V,hL,
      ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x hx hd hlw hi
    have H' := (Decay.goal (H*t+e/2)).lt hlw (by rw [← ht];linarith)
    filter_upwards [hx,hd,H'] with n hn hm ht'
    exact ⟨hi,hn,hm,ht'.le⟩
  filter_upwards [Past.large_eventually good] with n hn
  have sub : goodTimes b a V c t H δ v e n ⊆ Icc (0:ℝ) 1 := fun _ h => h.1
  exact hn.trans (ENNReal.toReal_mono ((measure_mono sub).trans_lt
    (isCompact_Icc.measure_lt_top (μ:=volume))).ne (Measure.restrict_le_self _))


theorem separated_tubes (hb : 1 < b) (ha : 0 < a) (haβ : a < β) (hβ' : β < 1)
    (amp : b^(-a)*‖c‖ = b^(-β))
    (input : ∀ θ, IntervalInput (track (curve b β θ)) (min (3-2*β) (1/β)))
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (ht : t = exponent P b (b^(-a))) (drop : t < min 2 (1/a)) :
    ∃ δ e : ℝ, 0 < δ ∧ 0 < e ∧ ∀ H : ℝ, a*Real.log b < H →
    ∀ᵐ V ∂P, ∀ᶠ n in atTop, ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ Icc (0:ℝ) 1 ∧
      31/32 ≤ volume.real G ∧
      ∀ A : Set ℝ, MeasurableSet A → A ⊆ G → 1/2 ≤ volume.real A →
        ∃ (y : Plane) (μ : Measure ℝ), IsProbabilityMeasure μ ∧
          μ ≤ ENNReal.ofReal (target (-H*t-e) n) • volume ∧
          (∀ᵐ x ∂μ, x ∈ A) ∧
          (∀ᵐ x ∂μ, dist (planar b (b^(-a)) V x) y ≤ target H n) ∧
          ∀ z, μ (columns b (b^(-a)) V c ⁻¹' ball z (target δ n)) ≤ ENNReal.ofReal (target e n) := by
  obtain ⟨δ,v,pδ,hδ,pv,hv,gap⟩ := choose_window hb ha haβ drop
  let e := (δ*v - (a*Real.log b)*t)/5
  have pe : 0 < e := div_pos (sub_pos.mpr gap) (by norm_num)
  refine ⟨δ,e,pδ,pe,fun H pH => ?_⟩
  have pb := zero_lt_one.trans hb
  have p := Real.log_pos hb
  have pl := Real.rpow_pos_of_pos pb (-a)
  have hβ := ha.trans haβ
  obtain ⟨hl,hl',_⟩ := subcritical_params hb hβ hβ'
  rw [← amp] at hl hl'
  obtain ⟨K,hK,mod⟩ := columns_scale hb pl hl hl'
  have di := (Decay.geom pb).inv.change (neg_neg _)
  have sh := di.lt (Decay.constant (by norm_num : (0:ℝ) < 1/2)) p
  have small := ((Decay.geom ((inv_pos.mpr pb).trans hl)).scale hK).lt (Decay.goal δ)
    (by rw [amp,Real.log_rpow pb,neg_mul,neg_neg];exact hδ)
  have size := (Decay.constant (by norm_num : (0:ℝ) < 2)).lt
    ((Decay.goal (-H*t-e)).multiply (Decay.goal (H*t+e/2))) (by linarith)
  have cost := ((Decay.goal (-H*t-e)).multiply
    ((Decay.goal (Real.log b + t*(H-a*Real.log b)-e)).multiply (Decay.goal (δ*v-e)))).lt
    (di.multiply (Decay.goal e)) (by unfold e;nlinarith)
  filter_upwards [large_times hb ha (haβ.trans hβ') hβ hβ' amp input erg inv ht pe pH pδ pv hv]
    with V hV
  filter_upwards [hV,small,size,cost,sh] with n big sm sz co hsh
  let G := goodTimes b a V c t H δ v e n
  let F := planar b (b^(-a)) V
  have mg : MeasurableSet G := tests_meas (measurable_planar ..) (columns_meas ..) ..
  have sub : G ⊆ Icc (0:ℝ) 1 := fun _ hx => hx.1
  refine ⟨G,mg,sub,big,fun A ma hA ba => ?_⟩
  have pos (u : ℝ) : 0 < target u n := pow_pos (Real.exp_pos _) _
  have fin : IsFiniteMeasure (imageLaw b (b^(-a)) V (Icc (-1) 2)) := by unfold imageLaw;infer_instance
  obtain ⟨y,μ,hμ,dom,typ,cov,_⟩ := Past.select_cell (V:=V) (b:=b) (l:=b^(-a)) (D:=0)
    (M:=(imageLaw b (b^(-a)) V (Icc (-1) 2)).real univ)
    (half_pos (pos H)) (pos (H*t+e/2)) (pos _) sz.le ma (hA.trans sub) ba
    (fun x hx => (hA hx).2.2.2) (fun x _ => measureReal_mono (subset_univ _))
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at cov
  refine ⟨y,μ,hμ,dom,typ,cov,?_⟩
  exact tube_law (columns_meas ..) (measurable_planar ..) mg sub
    (inv_pos.mpr (pow_pos pb n)) hsh.le
    (fun x _ u _ hx => (mod V n u x hx).trans sm.le)
    (fun x hx => hx.2.1) (fun x hx => hx.2.2.1) dom
    (typ.mono fun _ hx => hA hx) cov (pos _).le (pos _).le co.le

end ComplexWeierstrass.Response
