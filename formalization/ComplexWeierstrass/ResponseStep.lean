import ComplexWeierstrass.ResponseFavour
import ComplexWeierstrass.ResponseMass

/-! The mass inequality forced by a drop of the exponent at the rougher parameter. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {a β H K t δ ε e : ℝ}

def rich (b l : ℝ) (c : ℂ) (t H δ e : ℝ) (n : ℕ) :=
  {V : PhaseTorus | ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ Icc (0:ℝ) 1 ∧
      31/32 ≤ volume.real G ∧
      ∀ A : Set ℝ, MeasurableSet A → A ⊆ G → 1/2 ≤ volume.real A →
        ∃ (y : Plane) (μ : Measure ℝ), IsProbabilityMeasure μ ∧
          μ ≤ ENNReal.ofReal (target (-H*t-e) n) • volume ∧
          (∀ᵐ x ∂μ, x ∈ A) ∧
          (∀ᵐ x ∂μ, dist (planar b l V x) y ≤ target H n) ∧
          ∀ z, μ (columns b l V c ⁻¹' ball z (target δ n)) ≤ ENNReal.ofReal (target e n)}

theorem centre_bound {D J p r M : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {V : PhaseTorus} {y : Plane} (pp : 0 < p) (hr : r ≤ 1) (_mf : Measurable (planar b l V))
    (near : ∀ᵐ x ∂μ, dist (planar b l V x) y ≤ p)
    (test : ∀ᵐ x ∂μ, (V,x) ∈ coarse b l ((J+2*D+4)*p) M) :
    (Fibres.length.map (planar b l V)).real (closedBall y ((J+1)*p+2*(p*D)+p*(r/8))) ≤ M := by
  obtain ⟨x,hx,h⟩ := (near.and test).exists
  refine (measureReal_mono ?_).trans (show (Fibres.length.map (planar b l V)).real
    (closedBall (planar b l V x) ((J+2*D+4)*p)) ≤ M from h)
  intro w hw
  refine mem_closedBall.mpr ((dist_triangle _ y _).trans ?_)
  rw [dist_comm y]
  nlinarith [mem_closedBall.mp hw,mul_le_mul_of_nonneg_left hr pp.le]

theorem mass_step (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1) (hc : complexPhaseGroup c = phaseGroup b)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (ht : t = exponent P b l) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
    ∀ K H δ e ε : ℝ, 0 < K → 0 < H → 0 < ε → ε < K →
    ∀ k : ℕ, 0 < k → H = -Real.log (l^k) →
    ∀ᶠ n in atTop, 31/32 ≤ P.real (rich b l c t H δ e n) →
      C*q^(k*n) ≤ target K n / 4 →
      target ((H+K)*t+ε) n ≤ 8*target (H*t-ε) n *
        (target (K*t-ε) n*target e n + (4*target K n/target δ n)*target (K-ε) n) := by
  obtain ⟨C,q,D,pc,pq,hq,pd,H₁⟩ := obstruction hb hl hl' hs hs'
  obtain ⟨J,pj,H₂⟩ := favourable hb hl hl'
  refine ⟨C,q,pc,pq,hq,?_⟩
  intro K H δ e ε pK pH pe he k pk hh
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have bigE := large_caps hb hl hl' erg inv ht pK pe he (by norm_num : (1023:ℝ)/1024 < 1)
  have bigF := enough hb hl hl' erg inv ht pK pH pe k pk hh
    (by positivity : 0 < J+2*D+4)
  filter_upwards [bigE,bigF,(Decay.goal K).lt (Decay.constant zero_lt_one) pK]
    with n hE hF hr
  intro hR err
  let N := k*n
  let r := target K n
  let p := l^N
  let m := target ((H+K)*t+ε) n
  let M := target (H*t-ε) n
  let Q := coarse b l ((J+2*D+4)*p) M
  let F := abundant b l (p*(r/8)) m (b^N)⁻¹
  obtain ⟨E,me,sub,big,caps⟩ := hE
  have mf : MeasurableSet F := abundant_meas ..
  have mq : MeasurableSet Q := coarse_meas ..
  obtain ⟨V,hV,U,mu,hu,test⟩ := choose hb l hc erg inv N me mf mq
    (fun z hz => ⟨mem_univ _,hz.1⟩) big hF.2 hF.1 hR
  obtain ⟨G,mg,sg,bg,sel⟩ := hV
  have bg' : 31/32 ≤ Fibres.length.real G := by
    rwa [Fibres.length,measureReal_restrict_apply mg,inter_eq_self_of_subset_left sg]
  have ba : 1/2 ≤ volume.real (G ∩ U) := by
    have H₃ := real_inter_bound (μ:=Fibres.length) mg mu
    rw [Fibres.length,measureReal_restrict_apply (mg.inter mu),
      inter_eq_self_of_subset_left (inter_subset_left.trans sg)] at H₃
    unfold Fibres.length at bg' hu
    linarith
  obtain ⟨y,μ,hμ,_,typ,tube,sep⟩ := sel _ (mg.inter mu) inter_subset_left ba
  have eq : target H n = p := by
    rw [target,hh,neg_neg,Real.exp_log (pow_pos pl k),← pow_mul]
  rw [eq] at tube
  have pos (x : ℝ) : 0 < target x n := pow_pos (Real.exp_pos _) _
  have favs := H₂ V c N E F me mf y r m
    (fun z hz => ⟨Icc_subset_Icc (by positivity) le_rfl hz.1,hz.2⟩)
    (fun z hz => (sub hz).2) μ tube (typ.mono fun x hx => (test x hx.2).2)
  have up := centre_bound (J:=J) (D:=D) (M:=M) (pow_pos pl N) hr.le
    (measurable_planar b l V) tube (typ.mono fun x hx => (test x hx.2).1)
  exact H₁ V N r _ _ _ _ err (pos _) (pos _) (pos _).le (pos _).le (pos _).le μ Fibres.length
    (inside b V N E) (inside_meas b V N me) (fun _ hx => (sub hx).2)
    (caps_inside hb hl hl' V N μ caps) sep y ((J+1)*p) m M (pos _) up favs

end ComplexWeierstrass.Response
