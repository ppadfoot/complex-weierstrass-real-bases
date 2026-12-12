import ComplexWeierstrass.PastVariance

/-! Reconstruction and integration on every fibre of the revealed past. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass MeasureTheory Set Pair
open scoped ENNReal Topology

variable {b q : ℝ}

instance (b : ℝ) : SecondCountableTopology (group b) :=
  TopologicalSpace.Subtype.secondCountableTopology (group b : Set PhaseTorus)

def revealed (n : ℕ) (u : group b) (i : Fin n) : Angle := coord u i

theorem revealed_delay (hb : b ≠ 0) (n : ℕ) (u z : group b) :
    revealed n (u + delay hb n z) = revealed n u := by
  funext i
  change coord u i + coord (delay hb n z) i = coord u i
  rw [delay_zero hb n z i.isLt,add_zero]

theorem coset (hb : b ≠ 0) (n : ℕ) (u v : group b) :
    revealed n v = revealed n u ↔ ∃ z, v = u + delay hb n z := by
  constructor
  · intro h
    let x := v-u
    have hx (j : ℤ) (hj : 0 ≤ j) : x.val (j-n) = 0 := by
      by_cases hjn : (n : ℤ) ≤ j
      · exact x.property.2 _ (by omega)
      let i : Fin n := ⟨(n-j-1).toNat,by omega⟩
      rw [show j-(n:ℤ) = Int.negSucc i by unfold i;dsimp;omega]
      exact sub_eq_zero.mpr (congrFun h i)
    let z : group b := ⟨fun j => x.val (j+ -(n:ℤ)),in_phase hb _ x.property.1,hx⟩
    refine ⟨z,?_⟩
    have eq : delay hb n z = x := by
      apply Subtype.ext
      funext j
      change x.val (j+(n:ℤ)+ -(n:ℤ)) = x.val j
      rw [add_neg_cancel_right]
    rw [eq,show x = v-u from rfl,add_sub_cancel]
  · rintro ⟨z,rfl⟩
    exact revealed_delay hb n u z

theorem delay_cont (hb : b ≠ 0) (n : ℕ) : Continuous (delay hb n) := by
  unfold delay
  apply Continuous.subtype_mk
  exact continuous_pi fun j => (continuous_apply (j+(n:ℤ))).comp continuous_subtype_val

def average (hb : b ≠ 0) (n : ℕ) (f : group b → ℝ) (u : group b) :=
  ∫ z, f (u + delay hb n z) ∂law b

theorem average_eq (hb : b ≠ 0) (n : ℕ) (f : group b → ℝ)
    {u v : group b} (h : revealed n v = revealed n u) :
    average hb n f v = average hb n f u := by
  obtain ⟨w,rfl⟩ := (coset hb n u v).mp h
  have ha (z : group b) : delay hb n (w+z) = delay hb n w + delay hb n z := rfl
  simpa only [average,ha,add_assoc] using integral_add_left_eq_self (μ:=law b)
    (fun z => f (u + delay hb n z)) w

theorem average_test (hb : b ≠ 0) (n : ℕ) {f g : group b → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (adapted : ∀ u v, revealed n u = revealed n v → g u = g v) :
    (∫ u, g u * average hb n f u ∂law b) = ∫ u, g u * f u ∂law b := by
  let F (u z : group b) := g (u+delay hb n z) * f (u+delay hb n z)
  have hc : Continuous (Function.uncurry F) := by
    have h := continuous_fst.add ((delay_cont hb n).comp continuous_snd :
      Continuous (fun p : group b × group b => delay hb n p.2))
    exact (hg.comp h).mul (hf.comp h)
  have left (u : group b) : g u * average hb n f u = ∫ z, F u z ∂law b := by
    unfold F average
    simp_rw [adapted _ _ (revealed_delay hb n u _),integral_const_mul]
  have right (z : group b) : (∫ u, F u z ∂law b) = ∫ u, g u * f u ∂law b := by
    simpa only [F,add_comm] using integral_add_left_eq_self (μ:=law b)
      (fun u => g u * f u) (delay hb n z)
  simp_rw [left]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)]
  simp [right]

def firstPart (q : ℝ) (τ : ℕ → Angle) (n : ℕ) (u : group b) :=
  ∑ i ∈ Finset.range n, q^(i+1) * form τ i u

def after (τ : ℕ → Angle) (n : ℕ) (u : group b) (i : ℕ) := τ (n+i)+ coord u (n+i)

theorem split (hb : b ≠ 0) (hq : 0 < q) (hq' : q < 1)
    (τ : ℕ → Angle) (n : ℕ) (u z : group b) :
    slope q τ (u + delay hb n z) =
      firstPart q τ n u + q^n * slope q (after τ n u) z := by
  unfold slope firstPart
  rw [← (slope_sum hq hq' τ (u + delay hb n z)).sum_add_tsum_nat_add n,← tsum_mul_left]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have e : χ b i (u + delay hb n z) = χ b i u := by
      rw [map_add,show χ b i (delay hb n z) = 0 from delay_zero hb n z (Finset.mem_range.mp hi),
        add_zero]
    rw [form,form,e]
  · apply tsum_congr
    intro i
    have e : χ b (n+i) (u + delay hb n z) = coord u (n+i) + χ b i z :=
      congrArg (coord u (n+i) + ·) (delay_same hb n z i)
    rw [Nat.add_comm i n,form,form,e,after,← add_assoc, Nat.add_assoc n i, pow_add, mul_assoc]

theorem covariance (hb : b ≠ 0) (E : PrimitiveEquation b) (hp : 2 ≤ E.p)
    (hq : 0 < q) (hq' : q < 1) (τ : ℕ → Angle) (n : ℕ) (u : group b) (y : ℝ) :
    (q^n)^2 * ((q^(E.P.natDegree+1))^2/2) ≤
      ∫ z, (slope q τ (u + delay hb n z) - y)^2 ∂law b := by
  let a := (y-firstPart q τ n u)/q^n
  refine le_trans (mul_le_mul_of_nonneg_left (variance hb E hp hq hq' (after τ n u) a)
    (sq_nonneg (q^n))) (le_of_eq ?_)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [split hb hq hq',← mul_pow]
  congr 1
  unfold a
  field_simp
  ring

theorem diameter (hb : b ≠ 0) (hq : 0 < q) (hq' : q < 1) (τ : ℕ → Angle)
    (n : ℕ) (u z w : group b) :
    |slope q τ (u + delay hb n z) - slope q τ (u + delay hb n w)| ≤
      q^n * (2*(q/(1-q))) := by
  rw [split hb hq hq',split hb hq hq',add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      abs_of_pos (by positivity : 0 < q^n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (slope_bound hq hq' _ _) (slope_bound hq hq' _ _))

end ComplexWeierstrass.Past
