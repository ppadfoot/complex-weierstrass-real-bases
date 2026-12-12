import ComplexWeierstrass.ErgodicStationary

/-! A direct proof of the nondegeneracy needed in §8. The predecessor
construction of the real project gives a perturbation with first past
coordinate 1/p. Primitivity rules out order two on its entire past. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.Branch Weierstrass.Predecessor Set Polynomial
open scoped ENNReal Topology

def group (b : ℝ) : AddSubgroup PhaseTorus where
  carrier := {z | z ∈ phaseGroup b ∧ ∀ j : ℤ, 0 ≤ j → z j = 0}
  zero_mem' := ⟨(phaseGroup b).zero_mem,fun _ _ => rfl⟩
  add_mem' := fun hx hy => ⟨(phaseGroup b).add_mem hx.1 hy.1,
    fun j hj => by rw [Pi.add_apply,hx.2 j hj,hy.2 j hj,zero_add]⟩
  neg_mem' := fun hx => ⟨(phaseGroup b).neg_mem hx.1,
    fun j hj => by rw [Pi.neg_apply,hx.2 j hj,neg_zero]⟩

theorem closed (b : ℝ) : IsClosed (group b : Set PhaseTorus) := by
  have hc : IsClosed (phaseGroup b : Set PhaseTorus) :=
    (phaseOrbit b).range.isClosed_topologicalClosure
  have h : IsClosed {z : PhaseTorus | ∀ j : ℤ, 0 ≤ j → z j = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) continuous_const
  exact hc.inter h

instance (b : ℝ) : CompactSpace (group b) :=
  isCompact_iff_compactSpace.mp (closed b).isCompact

theorem in_phase {b : ℝ} (hb : b ≠ 0) (n : ℤ) {z : PhaseTorus} (hz : z ∈ phaseGroup b) :
    (fun j => z (j+n)) ∈ phaseGroup b := by
  let T : PhaseTorus →+ PhaseTorus :=
    { toFun := fun V j => V (j+n)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hc : Continuous T := continuous_pi fun j => continuous_apply (j+n)
  have hc' : IsClosed (((phaseGroup b).comap T) : Set PhaseTorus) :=
    (phaseOrbit b).range.isClosed_topologicalClosure.preimage hc
  suffices h : (phaseOrbit b).range ≤ (phaseGroup b).comap T from
    (phaseOrbit b).range.topologicalClosure_minimal h hc' hz
  rintro _ ⟨x,rfl⟩
  show T (phaseOrbit b x) ∈ phaseGroup b
  apply (phaseOrbit b).range.le_topologicalClosure
  refine ⟨b^n*x,?_⟩
  funext j
  change (↑(b^j*(b^n*x)) : Transfer.Turn) = ↑(b^(j+n)*x)
  rw [zpow_add₀ hb,mul_assoc]

def delay {b : ℝ} (hb : b ≠ 0) (n : ℕ) (z : group b) : group b :=
  ⟨fun j => z.val (j+n),in_phase hb n z.property.1,
    fun j hj => z.property.2 _ (by omega)⟩

abbrev coord {b : ℝ} (z : group b) (k : ℕ) := z.val (Int.negSucc k)

theorem delay_same {b : ℝ} (hb : b ≠ 0) (n : ℕ) (z : group b) (k : ℕ) :
    coord (delay hb n z) (n+k) = coord z k := by
  change z.val (Int.negSucc (n+k)+(n:ℤ)) = z.val (Int.negSucc k)
  rw [show Int.negSucc (n+k)+(n:ℤ) = Int.negSucc k by omega]

theorem delay_zero {b : ℝ} (hb : b ≠ 0) (n : ℕ) (z : group b) {k : ℕ} (hk : k < n) :
    coord (delay hb n z) k = 0 :=
  z.property.2 (Int.negSucc k+(n:ℤ)) (by omega)

private theorem zero_lift (d : ℕ) (A : ℕ → ℤ) (m : ℕ) :
    rightLift d A 0 m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [rightLift]
    split
    · rfl
    · have hzero (j : Fin d) : rightLift d A 0 (m-d+j) = 0 := ih _ (by omega)
      simp [hzero]

theorem seed {b : ℝ} (hb : b ≠ 0) (E : PrimitiveEquation b) (hp : 2 ≤ E.p) :
    ∃ z : group b, coord z 0 ≠ 0 ∧ ∀ m : ℤ, applyPoly E.P z.val m = 0 := by
  let I : ℕ → Fin E.p := fun _ => ⟨1,hp⟩
  let V := twoSided (E.d+1) E.a 0 I
  have hV : V ∈ phaseGroup b := twoSided_mem hb (positive_digits E) (E.d+1) E.a E.leading
    (fun Q hQ => by rw [characteristic_form,←E.recurrence_polynomial];exact (E.annihilator Q).mp hQ) _ _
  have van (j : ℤ) (hj : 0 ≤ j) : V j = 0 := by
    lift j to ℕ using hj
    change (↑(rightLift (E.d+1) (coefficient E.p E.a) 0 j) : Transfer.Turn) = 0
    rw [zero_lift,AddCircle.coe_zero]
  let z : group b := ⟨V,hV,van⟩
  refine ⟨z,?_,fun m => ?_⟩
  · have eq : coord z 0 = (↑(1/(E.p:ℝ)) : Transfer.Turn) := by
      change (↑(pathState (E.d+1) (fun i => (E.a i:ℝ)) E.p 0 I 1 0) : Transfer.Turn) = _
      simp [pathState,predecessor,I]
    have h₁ : 1 < (E.p:ℝ) := by exact_mod_cast hp
    have h₀ : 0 < (E.p:ℝ) := zero_lt_one.trans h₁
    have h : 1/(E.p:ℝ) ∈ Ico (0:ℝ) 1 :=
      ⟨by positivity,by rw [one_div];exact inv_lt_one_of_one_lt₀ h₁⟩
    rw [eq,ne_eq,AddCircle.coe_eq_zero_iff_of_mem_Ico h]
    positivity
  · have eq : characteristic E.p (E.d+1) E.a = E.P := by
      rw [characteristic_form,← E.recurrence_polynomial]
    rw [← eq]
    exact twoSided_recurrence (positive_digits E) (E.d+1) E.a E.leading 0 I m

private theorem odd_coeff {b : ℝ} (E : PrimitiveEquation b) :
    ∃ k : ℕ, ¬ (2:ℤ) ∣ E.P.coeff k := by
  by_contra! h
  have H := isPrimitive_iff_isUnit_of_C_dvd.mp E.primitive 2 ((C_dvd_iff_dvd_coeff _ _).mpr h)
  norm_num [Int.isUnit_iff] at H

/-- Some past character has nontrivial square, including the case p = 2.
The proof reads the recurrence at the first odd coefficient. -/
theorem square_witness {b : ℝ} (hb : b ≠ 0) (E : PrimitiveEquation b) (hp : 2 ≤ E.p) :
    ∃ k ≤ E.P.natDegree, ∃ z : group b, coord z k + coord z k ≠ 0 := by
  classical
  obtain ⟨z,hz,rel⟩ := seed hb E hp
  let k := Nat.find (odd_coeff E)
  have hk : ¬(2:ℤ) ∣ E.P.coeff k := Nat.find_spec (odd_coeff E)
  have small : k ≤ E.P.natDegree := by
    by_contra! h
    exact hk (by rw [coeff_eq_zero_of_natDegree_lt h];exact dvd_zero _)
  by_contra! bad
  let m := Int.negSucc k
  have even (i : ℕ) (hi : i ≤ k) :
      (2:ℤ) • z.val (m+i) = 0 := by
    rw [show m+(i:ℤ) = Int.negSucc (k-i) by unfold m;omega,two_zsmul]
    exact bad (k-i) (by omega) z
  have eq (i : ℕ) (hi : i ≤ k) : E.P.coeff i • z.val (m+i) =
      (E.P.coeff i % 2) • z.val (m+i) := by
    have e := congrArg (fun n : ℤ => n • z.val (m+i)) (Int.emod_add_mul_ediv (E.P.coeff i) 2)
    simp only [add_zsmul,mul_comm (2:ℤ),mul_smul,even i hi,smul_zero,add_zero] at e
    exact e.symm
  have zero := rel m
  rw [E.P.as_sum_range,applyPoly_sum] at zero
  simp only [applyPoly_monomial] at zero
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))] at zero
  · have odd : E.P.coeff k % 2 = 1 := by
      exact (Int.emod_two_eq_zero_or_one _).resolve_left (mt Int.dvd_iff_emod_eq_zero.mpr hk)
    rw [eq k le_rfl,odd,one_zsmul,show m+(k:ℤ) = Int.negSucc 0 by unfold m;omega] at zero
    exact hz zero
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · have hdiv : (2:ℤ) ∣ E.P.coeff j := of_not_not (Nat.find_min (odd_coeff E) h)
      rw [eq j h.le,Int.dvd_iff_emod_eq_zero.mp hdiv,zero_smul]
    · rw [z.property.2 _ (by unfold m;omega),smul_zero]

end ComplexWeierstrass.Past
