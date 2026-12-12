import ComplexWeierstrass.ResponseStep

/-! A sharp graph bound at a smoother parameter implies the sharp bound at the original parameter. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Return
variable {a β t δ e H K ε : ℝ} {P : Measure PhaseTorus} [IsProbabilityMeasure P]

theorem impossible (gap : 3*ε < e) (gap' : 3*ε < K*(2-t)-δ) (H : ℝ) :
    ∀ᶠ n in atTop,
      8*target (H*t-ε) n * (target (K*t-ε) n*target e n +
        (4*target K n/target δ n)*target (K-ε) n) < target ((H+K)*t+ε) n := by
  have up := (Decay.goal (H*t-ε)).scale (show (0:ℝ) < 8 by norm_num)
  have low := (Decay.goal ((H+K)*t+ε)).div_const (show (0:ℝ) < 2 by norm_num)
  have u := (up.multiply ((Decay.goal (K*t-ε)).multiply (Decay.goal e))).lt low (by nlinarith)
  have v := (up.multiply ((((Decay.goal K).scale (by norm_num : (0:ℝ) < 4)).multiply
    (Decay.goal δ).inv).multiply (Decay.goal (K-ε)))).lt low (by nlinarith)
  filter_upwards [u,v] with n a b
  rw [div_eq_mul_inv,mul_add]
  linarith

theorem exponent_step (hb : 1 < b) (ha : 0 < a) (haβ : a < β) (hβ' : β < 1)
    (amp : b^(-a)*‖c‖ = b^(-β)) (hc : complexPhaseGroup c = phaseGroup b)
    (input : ∀ θ, IntervalInput (track (curve b β θ)) (min (3-2*β) (1/β)))
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    exponent P b (b^(-a)) = min 2 (1/a) := by
  have ha' := haβ.trans hβ'
  have pb := zero_lt_one.trans hb
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha'
  obtain ⟨hs,hs',_⟩ := subcritical_params hb (ha.trans haβ) hβ'
  rw [← amp] at hs hs'
  let t := exponent P b (b^(-a))
  have hu := (exponent_bounds hb ha ha' erg inv).2
  refine hu.eq_or_lt.resolve_right fun (drop : t < min 2 (1/a)) => ?_
  obtain ⟨δ,e,pδ,pe,sep⟩ := separated_tubes hb ha haβ hβ' amp input erg inv rfl drop
  obtain ⟨C,q,pc,pq,hq,gain⟩ := mass_step hb hl hl' hs hs' hc erg inv (t:=t) rfl
  have pt := sub_pos.mpr (lt_min_iff.mp drop).1
  obtain ⟨K,hK⟩ := exists_gt (δ/(2-t))
  have pK := (div_pos pδ pt).trans hK
  have diff := sub_pos.mpr ((div_lt_iff₀ pt).mp hK)
  have tol : 0 < min K (min (e/3) ((K*(2-t)-δ)/3)) := by positivity
  obtain ⟨ε,pε,hε⟩ := exists_between tol
  simp only [lt_min_iff] at hε
  have pq' := neg_pos.mpr (Real.log_neg pq hq)
  obtain ⟨k,hk⟩ := exists_nat_gt (max (K/(-Real.log q)) 1)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hk
  have pk : 0 < k := by exact_mod_cast zero_lt_one.trans h₂
  let H := -Real.log ((b^(-a))^k)
  have pH : a*Real.log b < H := by
    unfold H
    rw [Real.log_pow,Real.log_rpow pb,neg_mul,mul_neg,neg_neg]
    exact lt_mul_of_one_lt_left (mul_pos ha (Real.log_pos hb)) h₂
  have hR : ∀ᶠ n in atTop, 31/32 ≤ P.real (rich b (b^(-a)) c t H δ e n) :=
    Past.large_eventually (sep H pH)
  have bound := gain K H δ e ε pK ((mul_pos ha (Real.log_pos hb)).trans pH) pε hε.1 k pk rfl
  have dE : Decay (fun n : ℕ => C * q^(k*n)) (k*(-Real.log q)) := by
    simp_rw [pow_mul]
    exact ((Decay.geom (pow_pos pq k)).scale pc).change (by rw [Real.log_pow];ring)
  have err := dE.lt ((Decay.goal K).div_const (show (0:ℝ) < 4 by norm_num))
    ((div_lt_iff₀ pq').mp h₁)
  have bad := impossible (e:=e) (ε:=ε) (K:=K) (t:=t) (δ:=δ)
    (by linarith [hε.2.1]) (by linarith [hε.2.2]) H
  have no : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [hR,bound,err,bad] with n r g er lt
    exact lt.not_ge (g r er.le)
  exact no.exists.choose_spec

def Sharp (b a : ℝ) :=
  ∀ θ, IntervalInput (track (curve b a θ)) (min (3-2*a) (1/a))

theorem graph_step (hb : 1 < b) (ha : 0 < a) (haβ : a < β) (hβ' : β < 1)
    (amp : b^(-a)*‖c‖ = b^(-β)) (hc : complexPhaseGroup c = phaseGroup b)
    (input : Sharp b β) : Sharp b a := by
  have ha' := haβ.trans hβ'
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha'
  have he : 1+(1-a)*min 2 (1/a) = min (3-2*a) (1/a) := by
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr ha'.le),add_min]
    congr 1
    · ring
    · field_simp
      ring
  intro θ
  rw [← he]
  apply stationary_transfer hb ha ha' (by positivity) _ θ
  apply of_ergodic hb
  intro P _ erg inv
  exact (height_test hb hl hl' erg inv).mpr
    (exponent_step hb ha haβ hβ' amp hc input erg inv).ge

end ComplexWeierstrass.Response
