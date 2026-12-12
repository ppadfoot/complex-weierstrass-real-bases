import ComplexWeierstrass.BoundaryEnds

/-! Summing the critical approximation uniformly over the phase, time, direction and block length. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

def past (n : ℕ) := Finset.Ico (-(n:ℤ)) 0

def piece (V : PhaseTorus) (c u : ℂ) (n : ℕ) (j : ℤ) :=
  if j ∈ past n then drift V c u j else 0

def slope (V : PhaseTorus) (c u : ℂ) (n : ℕ) := ∑ j ∈ past n, drift V c u j

theorem piece_sum (V : PhaseTorus) (c u : ℂ) (n : ℕ) :
    HasSum (piece V c u n) (slope V c u n) := by
  have H : HasSum (piece V c u n) (∑ j ∈ past n, piece V c u n j) :=
    hasSum_sum_of_ne_finset_zero fun j h => if_neg h
  convert! H using 1
  exact Finset.sum_congr rfl fun j hj => (if_pos hj).symm

def constant : ℝ := 2*τ + 2*τ^3

theorem term_control (pb : 0 < b) (pl : 0 < l) (pc : 0 < ‖c‖) (eq : b*l*‖c‖ = 1)
    (V : PhaseTorus) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) (j : ℤ) :
    ‖delta b l V c u n x j - ((‖c‖^n:ℝ):ℂ)*((x:ℂ)*piece V c u n j)‖ ≤
      ‖c‖^n * constant * (bump b⁻¹ j + bump ‖c‖ (j+n)) := by
  have pt := tau_pos
  have pa := bump_pos (inv_pos.mpr pb) j
  have pd := bump_pos pc (j+n)
  have p := pow_pos pc n
  have h : ‖c‖^n * (2*τ) ≤ ‖c‖^n * constant :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) p.le
  have h' : ‖c‖^n * (2*τ^3) ≤ ‖c‖^n * constant :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) p.le
  by_cases hj : 0 ≤ j
  · have H : j ∉ past n := by simp [past,hj.not_gt]
    rw [piece,if_neg H,mul_zero,mul_zero,sub_zero]
    exact (pos_error pb pl pc eq V hx hu n hj).trans
      (mul_le_mul h (le_add_of_nonneg_right pd.le) pa.le (by unfold constant;positivity))
  by_cases hn : j < -(n:ℤ)
  · have H : j ∉ past n := by simp [past,hn.not_ge]
    rw [piece,if_neg H,mul_zero,mul_zero,sub_zero]
    exact (tail_error pb pl pc eq V hx u n hn).trans
      (mul_le_mul h (le_add_of_nonneg_left pa.le) pd.le (by unfold constant;positivity))
  rw [piece,if_pos (show j ∈ past n from Finset.mem_Ico.mpr ⟨le_of_not_gt hn,lt_of_not_ge hj⟩)]
  exact (middle_error pb pl pc eq V hx hu n (le_of_not_gt hn) (lt_of_not_ge hj)).trans
    (mul_le_mul_of_nonneg_right h' (by positivity))

theorem error_sum {f : ℤ → ℂ} {z : ℂ} {s r t : ℝ} (n : ℕ)
    (sb : Summable (bump r)) (sc : Summable (bump t))
    (h : HasSum f z) (cost : ∀ j, ‖f j‖ ≤ s * constant * (bump r j + bump t (j+n))) :
    ‖z‖ ≤ s * (constant*((∑' j, bump r j)+(∑' j, bump t j))) := by
  have ss : Summable (fun j : ℤ => bump t (j+n)) :=
    ((Equiv.addRight (n:ℤ)).summable_iff (f:=bump t)).mpr sc
  have hh : Summable (fun j : ℤ => s * constant * (bump r j + bump t (j+n))) :=
    (sb.add ss).mul_left (s * constant)
  have bd := (norm_tsum_le_tsum_norm h.summable.norm).trans
    (h.summable.norm.tsum_le_tsum cost hh)
  have ht : (∑' j : ℤ, bump t (j+n)) = ∑' j, bump t j :=
    (Equiv.addRight (n:ℤ)).tsum_eq (bump t)
  rw [h.tsum_eq,tsum_mul_left,sb.tsum_add ss,ht,mul_assoc s constant] at bd
  exact bd

theorem coords (a b : Plane) (x s : ℝ) (d : ℂ) :
    dist a (b+s • (x • splitC d)) ≤ ‖join a-join b-(s:ℂ)*((x:ℂ)*d)‖ := by
  have eq : splitC (join a-join b-(s:ℂ)*((x:ℂ)*d)) =
      a-b-s • (x • splitC d) := by simp [Response.join,splitC,Prod.ext_iff]
  rw [dist_eq_norm,← sub_sub,← eq]
  exact split_bound _

theorem approximate (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (pc : 0 < ‖c‖) (hc : ‖c‖ < 1) (eq : b*l*‖c‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : PhaseTorus) (u : ℂ), ‖u‖ ≤ 1 →
      ∀ (n : ℕ) (x : ℝ), x ∈ Icc (0:ℝ) 1 →
        dist (planar b l (V + complexPhaseOrbit c (‖c‖^n • u)) x)
          (planar b l V x + ‖c‖^n • (x • splitC (slope V c u n))) ≤ ‖c‖^n*C := by
  have pb := zero_lt_one.trans hb
  have pl := (inv_pos.mpr pb).trans hl
  have sb := bump_sum (inv_pos.mpr pb) (inv_lt_one_of_one_lt₀ hb)
  have sc := bump_sum pc hc
  have p1 := sb.tsum_pos (fun j => (bump_pos (inv_pos.mpr pb) j).le) 0 (bump_pos (inv_pos.mpr pb) 0)
  have p2 := sc.tsum_pos (fun j => (bump_pos pc j).le) 0 (bump_pos pc 0)
  have pk : 0 < constant := by have := tau_pos;unfold constant;positivity
  refine ⟨constant*((∑' j, bump b⁻¹ j)+(∑' j, bump ‖c‖ j)),by positivity,?_⟩
  intro V u hu n x hx
  let W := V + complexPhaseOrbit c (‖c‖^n • u)
  have h := ((height_sum hb hl hl' W x).sub (height_sum hb hl hl' V x)).sub
    (((piece_sum V c u n).mul_left (x:ℂ)).mul_left ((‖c‖^n:ℝ):ℂ))
  refine (coords _ _ x (‖c‖^n) _).trans ?_
  exact error_sum n sb sc h (term_control pb pl pc eq V hx hu n)

end ComplexWeierstrass.Boundary
