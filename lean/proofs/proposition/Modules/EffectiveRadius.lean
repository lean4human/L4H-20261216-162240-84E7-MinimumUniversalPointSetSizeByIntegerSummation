import LimitPolynomial

namespace IntegerDrawing
open Finset MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def mvCoeffSize (p : MvPolynomial ι ℤ) : ℕ :=
  ∑ b ∈ p.support, (p.coeff b).natAbs

omit [Fintype ι] [DecidableEq ι] in
theorem mvCoeffSize_on {p : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : p.support ⊆ s) : mvCoeffSize p = ∑ b ∈ s, (p.coeff b).natAbs := by
  classical
  apply sum_subset h
  intro b _ hb
  rw [MvPolynomial.notMem_support_iff.mp hb, Int.natAbs_zero]

omit [Fintype ι] in
theorem mvCoeffSize_monomial (b : ι →₀ ℕ) (c : ℤ) :
    mvCoeffSize (monomial b c) = c.natAbs := by
  classical
  rw [mvCoeffSize_on support_monomial_subset, sum_singleton, coeff_monomial]
  simp

omit [Fintype ι] in
theorem mvCoeffSize_add (p q : MvPolynomial ι ℤ) :
    mvCoeffSize (p+q) ≤ mvCoeffSize p + mvCoeffSize q := by
  classical
  rw [mvCoeffSize_on (support_add (p := p) (q := q)),
    mvCoeffSize_on (p := p) (s := p.support ∪ q.support) subset_union_left,
    mvCoeffSize_on (p := q) (s := p.support ∪ q.support) subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun i _ => Int.natAbs_add_le (p.coeff i) (q.coeff i)

omit [Fintype ι] in
theorem mvCoeffSize_sum {I : Type*} (s : Finset I) (p : I → MvPolynomial ι ℤ) :
    mvCoeffSize (∑ i ∈ s, p i) ≤ ∑ i ∈ s, mvCoeffSize (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvCoeffSize]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (mvCoeffSize_add _ _).trans (Nat.add_le_add_left ih _)

omit [Fintype ι] in
theorem mvCoeffSize_mul (p q : MvPolynomial ι ℤ) :
    mvCoeffSize (p*q) ≤ mvCoeffSize p * mvCoeffSize q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum]
  simp only [sum_mul, mul_sum, monomial_mul_monomial]
  refine (mvCoeffSize_sum _ _).trans ?_
  unfold mvCoeffSize
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  refine (mvCoeffSize_sum _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mvCoeffSize_monomial, Int.natAbs_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem mvCoeffSize_neg (p : MvPolynomial ι ℤ) : mvCoeffSize (-p) = mvCoeffSize p := by
  simp only [mvCoeffSize, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

omit [Fintype ι] in
theorem mvCoeffSize_sub (p q : MvPolynomial ι ℤ) :
    mvCoeffSize (p-q) ≤ mvCoeffSize p + mvCoeffSize q := by
  simpa only [sub_eq_add_neg, mvCoeffSize_neg] using mvCoeffSize_add p (-q)

omit [DecidableEq ι] in
theorem weight_eq_finsupp_sum (b : ι →₀ ℕ) :
    weight (fun i => b i) = b.sum fun _ e => e := by
  rw [weight, b.sum_fintype _ (fun _ => rfl)]

theorem degree_pderiv_support (Q : MvPolynomial ι ℤ) (hdegree : Q.totalDegree ≤ 4)
    (i : ι) {b : ι →₀ ℕ} (hb : b ∈ (pderiv i Q).support) :
    weight (fun j => b j) ≤ 3 := by
  have hmem : b + Finsupp.single i 1 ∈ Q.support := by
    rw [mem_support_iff, coeff_pderiv] at hb
    rw [mem_support_iff]
    exact fun h => hb (by simp [h])
  have hd := (le_totalDegree hmem).trans hdegree
  rw [← weight_eq_finsupp_sum, weight] at hd
  simp only [Finsupp.add_apply, sum_add_distrib] at hd
  simp only [Finsupp.single_apply, sum_ite_eq, mem_univ, ite_true] at hd
  change weight (fun j => b j) + 1 ≤ 4 at hd
  omega

theorem size_pderiv (Q : MvPolynomial ι ℤ) (hdegree : Q.totalDegree ≤ 4) (i : ι) :
    mvCoeffSize (pderiv i Q) ≤ 4 * mvCoeffSize Q := by
  classical
  let e : (ι →₀ ℕ) ↪ (ι →₀ ℕ) := ⟨fun b => b + Finsupp.single i 1,
    fun _ _ h => add_right_cancel h⟩
  have hsub : (pderiv i Q).support.map e ⊆ Q.support := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
    rw [mem_support_iff, coeff_pderiv] at ha
    rw [mem_support_iff]
    intro hz
    change Q.coeff (a + Finsupp.single i 1) = 0 at hz
    exact ha (by rw [hz, zero_mul])
  calc
    mvCoeffSize (pderiv i Q) ≤ ∑ b ∈ (pderiv i Q).support, 4 * (Q.coeff (e b)).natAbs := by
      apply sum_le_sum
      intro b hb
      have hn : ((b i : ℤ) + 1).natAbs = b i + 1 := by
        rw [← Int.natCast_succ, Int.natAbs_natCast]
      rw [coeff_pderiv, Int.natAbs_mul, hn, mul_comm 4]
      change (Q.coeff (e b)).natAbs * (b i + 1) ≤ (Q.coeff (e b)).natAbs * 4
      apply Nat.mul_le_mul_left
      have h := degree_pderiv_support Q hdegree i hb
      have hle : b i ≤ weight (fun j => b j) :=
        single_le_sum (f := fun j => b j) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    _ = ∑ b ∈ (pderiv i Q).support.map e, 4 * (Q.coeff b).natAbs := by rw [sum_map]
    _ ≤ _ := by
      rw [mvCoeffSize, mul_sum]
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

theorem zero_within_radius (Q : MvPolynomial ι ℤ) (hdegree : Q.totalDegree ≤ 4)
    (hQ : ∀ x, 0 ≤ evalInt Q x) {p : ι → ℝ} (hp : evalInt Q p = 0)
    (K : ℕ) (hK : 1 ≤ K) (hsz : 4 * mvCoeffSize Q ≤ K) :
    ∃ x : ι → ℝ, evalInt Q x = 0 ∧ ∀ i, |x i| ≤
      ((5^Fintype.card ι).factorial * (1 + K^(4*Fintype.card ι+1))^(5^Fintype.card ι) : ℕ) + 1 := by
  classical
  let lift : (ι →₀ ℕ) ↪ Exp ι := ⟨fun b j => b j, fun _ _ h => Finsupp.ext (congrFun h)⟩
  let P (i : ι) := (pderiv i Q).support.map lift
  let coeff (i : ι) (b : Exp ι) : ℤ := -((pderiv i Q).coeff (Finsupp.equivFunOnFinite.symm b))
  have hval (b : ι →₀ ℕ) : (Finsupp.equivFunOnFinite.symm (lift b) : ι →₀ ℕ) = b :=
    Finsupp.equivFunOnFinite.symm_apply_apply b
  have hdeg (i : ι) (b : Exp ι) (hb : b ∈ P i) : weight b ≤ 3 := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
    exact degree_pderiv_support Q hdegree i ha
  have hcoeff (i : ι) : ∑ b ∈ P i, (coeff i b).natAbs ≤ K := by
    simp only [P, sum_map, coeff, hval, Int.natAbs_neg]
    exact (size_pderiv Q hdegree i).trans hsz
  apply zero_of_limit_bound Q hQ hp
  intro s y x hs hsInf hy hcrit i
  obtain ⟨B,hB,hsize,hroot⟩ := critical_polynomial P coeff hdeg K hK hcoeff i
  have hz (n : ℕ) := hroot (s n) (y n) (fun j => by
    rw [hcrit n j]
    simp only [P, sum_map, coeff, hval, Int.cast_neg, neg_mul]
    rw [sum_neg_distrib, mul_neg, evalInt, eval₂_eq']
    rfl)
  have hl := parameter_limit_root B s (fun n => y n i) (x i) hs hsInf
    ((continuous_apply i).continuousAt.tendsto.comp hy) hz
  exact integral_root_bound (topParameterPart_ne_zero hB) hl
    (fun j => (topParameterPart_coeff_bound B j).trans hsize)

end IntegerDrawing
