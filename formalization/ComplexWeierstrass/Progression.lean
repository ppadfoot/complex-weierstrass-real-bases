import ComplexWeierstrass.Selected

/-! Block scores on the selected arithmetic progression. A failed
step incurs a fixed loss to pay for the overlapping time intervals. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Set Metric Filter MeasureTheory
open scoped ENNReal Topology Classical

def points (L e m j : ℕ) := L+e+j*m
def steps (L R e m : ℕ) := (R-L-1-e)/m
def blockValue (m : ℕ) (D : ℝ) (P : Prop) : ℝ := if P then (m:ℝ)*D else -(m:ℝ)*8

theorem progression_score {L R m : ℕ} (hm : 0 < m) (fits : m ≤ R-L)
    (P : ℕ → Prop) {p D : ℝ} (hp : 0 ≤ p) (hD : 0 < D)
    (visits : p*((R-L:ℕ):ℝ) < (((Finset.Ico L R).filter P).card:ℝ)) :
    ∃ e < m, (∀ j ≤ steps L R e m, points L e m j ∈ Finset.Ico L R) ∧
      (p*(D+8)-8)*((R-L:ℕ):ℝ) - (2*p+1)*m*(D+8) ≤
        ∑ j ∈ Finset.range (steps L R e m), blockValue m D (P (points L e m j)) := by
  obtain ⟨e,he,inside,hL,_,good⟩ := Takagi.good_window_progression hm fits P hp visits
  refine ⟨e,he,inside,?_⟩
  let J := steps L R e m
  let S := (Finset.range J).filter (fun j => P (points L e m j))
  have a : (m:ℝ)*J ≤ ((R-L:ℕ):ℝ) := by exact_mod_cast hL
  have b : p*((R-L:ℕ):ℝ)-(2*p+1)*m ≤ (S.card:ℝ)*m :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr good))
  have eq (j : ℕ) : blockValue m D (P (points L e m j)) =
      (if P (points L e m j) then (m:ℝ)*(D+8) else 0) - m*8 := by
    unfold blockValue
    split <;> ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,nsmul_eq_mul]
  change _ ≤ (S.card:ℝ)*(m*(D+8))-(J:ℝ)*(m*8)
  linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ D+8 by linarith),a]

theorem progression_limit {A B p D w : ℝ} (hB : 0 < B) (hBA : B < A)
    (hw : w < (p*(D+8)-8)*(B⁻¹-A⁻¹)) (m : ℕ) :
    ∀ᶠ K : ℕ in atTop,
      K*w ≤ (p*(D+8)-8)*((windowStop B K-windowStart A K:ℕ):ℝ) - (2*p+1)*m*(D+8) := by
  obtain ⟨_,_,_,width,_⟩ := GraphWindow.endpoint_limits (q:=1) (by decide) hB hBA
  simp only [Nat.cast_one,one_mul] at width
  have h := (width.const_mul (p*(D+8)-8)).sub
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop ((2*p+1)*m*(D+8)))
  rw [sub_zero] at h
  filter_upwards [h.eventually (eventually_gt_nhds hw),eventually_gt_atTop 0] with K hK hk
  rw [← mul_div_assoc,← sub_div] at hK
  rw [mul_comm]
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr hk)).mp hK).le

theorem phase_state {b : ℝ} (hb : 1 < b) (θ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    physicalPhase b (fun j => ↑(extend θ j)) x n = state b θ n x := by
  funext k
  change (↑(extend θ (k+n)) : PhaseCircle) + ↑(b^k*(b^n*x)) = ↑(environment b (extend θ) n x k)
  rw [← AddCircle.coe_add,environment,add_comm (n:ℤ),zpow_add₀ (zero_lt_one.trans hb).ne',zpow_natCast]
  congr 1
  ring

end ComplexWeierstrass.Transfer
