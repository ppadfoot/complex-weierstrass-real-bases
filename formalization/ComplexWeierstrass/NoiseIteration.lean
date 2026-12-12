import ComplexWeierstrass.NoiseTree

/-! Scale iteration for compact-group perturbations. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass.StripProof MeasureTheory Set
open scoped ENNReal Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [AddCommGroup X] [IsTopologicalAddGroup X]
    {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]
    {D c r s q : ℝ} {n m : ℕ}

theorem averaged {L : X → X} (hL : Continuous L) {f : twins X n → ℝ} (hf : Continuous f) :
    (∫ w, ∫ x, f (w+repeatMap L x) ∂pairLaw μ n ∂pairLaw μ n) =
      ∫ w, f w ∂pairLaw μ n := by
  let _ : Measure.IsAddLeftInvariant (pairLaw μ n) := by
    unfold pairLaw copies;infer_instance
  have hc : Continuous (repeatMap (n:=n) L) :=
    (continuous_pi fun i => hL.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun i => hL.comp ((continuous_apply i).comp continuous_snd))
  have hi : Continuous (fun p : twins X n × twins X n => f (p.1+repeatMap L p.2)) :=
    hf.comp (continuous_fst.add (hc.comp continuous_snd))
  have eq (x : twins X n) :
      ∫ w, f (w+repeatMap L x) ∂pairLaw μ n = ∫ w, f w ∂pairLaw μ n := by
    simpa only [add_comm] using integral_add_left_eq_self (μ:=pairLaw μ n) f (repeatMap L x)
  rw [integral_integral_swap (integrate hi)]
  simp [eq]

def mass (μ : Measure X) (n : ℕ) (Z : X → Plane) (u : Plane) (s : ℝ) :=
  ∫ w, soft s (combined Z w-u) ∂pairLaw μ n

theorem one_step (hn : 0 < n) (hc : 0 < c) (hd : 0 ≤ D) (hs : 0 < s)
    {Z : X → Plane} {L : X → X} (hZ : Continuous Z) (hL : Continuous L)
    (h : ∀ y, spread (s*D) (s^2*c) μ (fun x => Z (y+L x)))
    (hr : 0 < r) (large : 2*D ≤ Real.pi * Real.sqrt n * r^2)
    (cover : 1 ≤ 2^m*r) (u : Plane) :
    mass μ n Z u (s*r) ≤ factor D c m * r^2 * mass μ n Z u s := by
  have hf {t : ℝ} (ht : 0 < t) : Continuous (fun w : twins X n => soft t (combined Z w-u)) :=
    (soft_cont ht).comp ((combined_cont hZ n).sub continuous_const)
  have hc' : Continuous (repeatMap (n:=n) L) :=
    (continuous_pi fun i => hL.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun i => hL.comp ((continuous_apply i).comp continuous_snd))
  have hi {t : ℝ} (ht : 0 < t) : Integrable
      (fun w => ∫ x, soft t (combined Z (w+repeatMap L x)-u) ∂pairLaw μ n) (pairLaw μ n) := by
    have H : Continuous (fun p : twins X n × twins X n =>
        soft t (combined Z (p.1+repeatMap L p.2)-u)) :=
      (hf ht).comp (continuous_fst.add (hc'.comp continuous_snd))
    exact (integrate (μ:=(pairLaw μ n).prod (pairLaw μ n)) H).integral_prod_left
  unfold mass
  rw [← averaged (μ:=μ) hL (hf (mul_pos hs hr)),← averaged (μ:=μ) hL (hf hs),← integral_const_mul]
  exact integral_mono (hi (mul_pos hs hr)) ((hi hs).const_mul _)
    (on_coset hn hc hd hs Z L h hr large cover u)

def branching (μ : Measure X) (q D c : ℝ) (Z : X → Plane) : Prop :=
  Continuous Z ∧ ∀ k : ℕ, ∃ L : X → X, Continuous L ∧
    ∀ y, spread (q^k*D) ((q^k)^2*c) μ (fun x => Z (y+L x))

theorem iterate {Z : X → Plane} (H : branching μ q D c Z)
    (hn : 0 < n) (hc : 0 < c) (hd : 0 ≤ D) (hq : 0 < q)
    (L : ℕ) (large : 2*D ≤ Real.pi * Real.sqrt n * (q^L)^2)
    (cover : 1 ≤ 2^m*q^L) (u : Plane) (k : ℕ) :
    mass μ n Z u ((q^L)^k) ≤ (factor D c m * (q^L)^2)^k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    have hi : Continuous (fun w : twins X n => soft 1 (combined Z w-u)) :=
      (soft_cont zero_lt_one).comp ((combined_cont H.1 n).sub continuous_const)
    exact (integral_mono (integrate (μ:=pairLaw μ n) hi) (integrable_const 1)
      (fun _ => soft_le zero_lt_one _)).trans_eq (by simp)
  | succ k ih =>
    obtain ⟨T,ht,h⟩ := H.2 (L*k)
    rw [pow_mul] at h
    rw [pow_succ,pow_succ' (factor D c m * (q^L)^2)]
    refine (one_step hn hc hd (by positivity) H.1 ht h (by positivity) large cover u).trans ?_
    have hf := factor_pos D hc m
    exact mul_le_mul_of_nonneg_left ih (by positivity)

end ComplexWeierstrass.Noise
