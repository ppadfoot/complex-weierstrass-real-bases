import ComplexWeierstrass.ConjugateWitness

/-! Uniform witnesses and a compact group of independent digits for the transverse parameter. -/
noncomputable section
namespace ComplexWeierstrass.Conjugate
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer Filter
open scoped ENNReal NNReal Topology

variable {c : ℂ} {b l d r M : ℝ}

theorem witnesses (hc : 0 < ‖c‖) (hc' : ‖c‖ < 1)
    (hd : 1 < d) (hs : d*‖c‖ < 1) :
    ∃ J : Finset ℂ, ∀ V, ∃ u ∈ J, scalar c d V u ≠ 0 := by
  let f (u : ℂ) := {V | scalar c d V u ≠ 0}
  have ho (u : ℂ) : IsOpen (f u) := isOpen_ne_fun
    (cont_scalar hd hs continuous_id continuous_const (fun _ => le_rfl)) continuous_const
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover f ho (fun V _ =>
    mem_iUnion.mpr (scalar_witness hc hc' hd hs V))
  refine ⟨J,fun V => ?_⟩
  obtain ⟨u,hu,he⟩ := mem_iUnion₂.mp (hJ (mem_univ V))
  exact ⟨u,hu,he⟩

abbrev Alphabet (J : Finset ℂ) := ↥J → Angle
abbrev Stream (J : Finset ℂ) := ℕ → Alphabet J

variable {J : Finset ℂ}

def digit (a : Alphabet J) : ℂ :=
  ∑ j : J, ((1 - (harmonicCos (a j):ℂ))/2)*j.val

theorem digit_cont (J : Finset ℂ) : Continuous (digit (J:=J)) := by
  unfold digit
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_const.sub (Complex.continuous_ofReal.comp
      (Past.cos_cont.comp (continuous_apply i)))).div_const _).mul continuous_const

@[simp] theorem digit_zero : digit (0 : Alphabet J) = 0 := by
  have H : harmonicCos 0 = 1 := by simpa using harmonicCos_coe 0
  simp [digit,H]

theorem digit_single (j : J) : ∃ a : Alphabet J, digit a = j.val := by
  classical
  let a : Alphabet J := fun i => if i = j then ↑(1/2:ℝ) else 0
  have h : harmonicCos 0 = 1 := by simpa using harmonicCos_coe 0
  have h' : harmonicCos ↑(1/2:ℝ) = -1 := by simpa only [zero_add,h] using half 0
  refine ⟨a,?_⟩
  unfold digit
  rw [Finset.sum_eq_single j]
  · simp only [a,if_true,h',Complex.ofReal_neg,Complex.ofReal_one];ring
  · intro i _ ne
    simp [a,ne,h]
  · simp

def code (c : ℂ) (z : Stream J) := ∑' i : ℕ, c^i * digit (z i)

theorem code_majorant (hc' : ‖c‖ < 1) (J : Finset ℂ) :
    ∃ f : ℕ → ℝ, Summable f ∧ ∀ i (z : Stream J), ‖c^i * digit (z i)‖ ≤ f i := by
  obtain ⟨K,h⟩ := isCompact_univ.exists_bound_of_continuousOn (digit_cont J).continuousOn
  refine ⟨fun i => ‖c‖^i*K,(summable_geometric_of_lt_one (norm_nonneg _) hc').mul_right K,?_⟩
  intro i z
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (h _ (mem_univ _)) (by positivity)

theorem code_cont (hc' : ‖c‖ < 1) (J : Finset ℂ) : Continuous (code c (J:=J)) := by
  obtain ⟨f,hf,h⟩ := code_majorant hc' J
  exact continuous_tsum (f:=fun i (z : Stream J) => c^i * digit (z i))
    (fun i => continuous_const.mul ((digit_cont J).comp (continuous_apply i))) hf h

@[simp] theorem code_zero (c : ℂ) : code c (0 : Stream J) = 0 := by simp [code]

theorem code_single (c : ℂ) (u : ℂ) (hu : u ∈ J) : ∃ z : Stream J, code c z = u := by
  obtain ⟨a,h⟩ := digit_single (⟨u,hu⟩ : J)
  refine ⟨fun i => if i = 0 then a else 0,?_⟩
  unfold code
  rw [tsum_eq_single 0]
  · simp [h]
  · intro i hi
    simp [hi]

def insertTail (k : ℕ) (z : Stream J) : Stream J := fun i => if i < k then 0 else z (i-k)
def tail (k : ℕ) (z : Stream J) : Stream J := fun i => z (i+k)
def initialSum (c : ℂ) (k : ℕ) (z : Stream J) := ∑ i ∈ Finset.range k, c^i * digit (z i)

theorem insert_cont (k : ℕ) : Continuous (insertTail k (J:=J)) := by
  apply continuous_pi
  intro i
  by_cases hi : i < k
  · simpa only [insertTail,if_pos hi] using (continuous_const (X:=Stream J) (y:=(0:Alphabet J)))
  · simpa only [insertTail,if_neg hi] using (continuous_apply (i-k) (A:=fun _ : ℕ => Alphabet J))

theorem code_split (hc' : ‖c‖ < 1) (k : ℕ) (y z : Stream J) :
    code c (y+insertTail k z) = initialSum c k y + c^k * code c (tail k y + z) := by
  obtain ⟨f,hf,h⟩ := code_majorant hc' J
  have H : Summable (fun i => c^i*digit ((y+insertTail k z) i)) :=
    .of_norm_bounded hf (fun i => h i _)
  unfold code initialSum
  rw [← H.sum_add_tsum_nat_add k,← tsum_mul_left]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [insertTail,Finset.mem_range.mp hi]
  · apply tsum_congr
    intro i
    simp only [Pi.add_apply,insertTail,tail,if_neg (by omega : ¬ i+k < k),
      Nat.add_sub_cancel,pow_add]
    ring

def law (J : Finset ℂ) : Measure (Stream J) := Measure.addHaarMeasure ⊤

instance (J : Finset ℂ) : IsProbabilityMeasure (law J) := by
  constructor
  simpa [law] using Measure.addHaarMeasure_self
    (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Stream J)))

instance (J : Finset ℂ) : Measure.IsAddLeftInvariant (law J) := by unfold law;infer_instance
instance (J : Finset ℂ) : Measure.IsOpenPosMeasure (law J) := by unfold law;infer_instance

end ComplexWeierstrass.Conjugate
