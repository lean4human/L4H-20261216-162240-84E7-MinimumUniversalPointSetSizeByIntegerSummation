import EffectiveRadius

namespace IntegerDrawing
open Finset MvPolynomial

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] in
theorem mvCoeffSize_X (i : I) : mvCoeffSize (X i : MvPolynomial I ℤ) = 1 := by
  exact mvCoeffSize_monomial _ _

omit [Fintype I] in
theorem mvCoeffSize_C (c : ℤ) : mvCoeffSize (C c : MvPolynomial I ℤ) = c.natAbs := by
  exact mvCoeffSize_monomial _ _

omit [Fintype I] [DecidableEq I] in
theorem totalDegree_sub_le (p q : MvPolynomial I ℤ) :
    (p-q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  simpa only [sub_eq_add_neg, totalDegree_neg] using totalDegree_add p (-q)

noncomputable def systemTerm (g : J → MvPolynomial (I ⊕ J) ℤ) (j : J) :
    MvPolynomial (I ⊕ J) ℤ :=
  g j - 1 - (X (Sum.inr j))^2

noncomputable def systemPolynomial (g : J → MvPolynomial (I ⊕ J) ℤ) :
    MvPolynomial (I ⊕ J) ℤ :=
  ∑ j : J, (systemTerm g j)^2

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem system_eval (g : J → MvPolynomial (I ⊕ J) ℤ) (x : I ⊕ J → ℝ) :
    evalInt (systemPolynomial g) x =
      ∑ j : J, (evalInt (g j) x - 1 - (x (Sum.inr j))^2)^2 := by
  classical
  change (eval₂Hom (Int.castRingHom ℝ) x) (∑ j, systemTerm g j ^ 2) = _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  simp only [systemTerm, map_pow, map_sub, map_one, coe_eval₂Hom, eval₂_X, evalInt]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem system_degree (g : J → MvPolynomial (I ⊕ J) ℤ)
    (hg : ∀ j, (g j).totalDegree ≤ 2) :
    (systemPolynomial g).totalDegree ≤ 4 := by
  classical
  apply totalDegree_finsetSum_le
  intro j hj
  have hterm : (systemTerm g j).totalDegree ≤ 2 := by
    unfold systemTerm
    apply (totalDegree_sub_le _ _).trans
    rw [totalDegree_X_pow]
    apply max_le
    · exact (totalDegree_sub_le _ _).trans (by simp [hg])
    · rfl
  rw [pow_two]
  exact (totalDegree_mul _ _).trans (by omega)

omit [Fintype I] in
theorem system_size (g : J → MvPolynomial (I ⊕ J) ℤ)
    (hg : ∀ j, mvCoeffSize (g j) ≤ 8) :
    mvCoeffSize (systemPolynomial g) ≤ 100 * Fintype.card J := by
  classical
  unfold systemPolynomial
  refine (mvCoeffSize_sum _ _).trans ?_
  have h (j : J) : mvCoeffSize (systemTerm g j) ≤ 10 := by
    unfold systemTerm
    have h1 : mvCoeffSize (1 : MvPolynomial (I ⊕ J) ℤ) = 1 :=
      mvCoeffSize_C (I := I ⊕ J) 1
    have h2 : mvCoeffSize ((X (Sum.inr j) : MvPolynomial (I ⊕ J) ℤ)^2) ≤ 1 := by
      rw [pow_two]
      exact (mvCoeffSize_mul _ _).trans (by simp only [mvCoeffSize_X, one_mul, le_refl])
    exact (mvCoeffSize_sub _ _).trans (by
      have hs := (mvCoeffSize_sub (g j) 1).trans (Nat.add_le_add_right (hg j) _)
      rw [h1] at hs
      omega)
  calc
    _ ≤ ∑ _ : J, 100 := by
      apply sum_le_sum
      intro j hj
      rw [pow_two]
      exact (mvCoeffSize_mul _ _).trans (Nat.mul_le_mul (h j) (h j))
    _ = _ := by simp [mul_comm]

theorem bounded_inequalities (g : J → MvPolynomial (I ⊕ J) ℤ)
    (hg : ∀ j, (g j).totalDegree ≤ 2)
    (hsize : ∀ j, mvCoeffSize (g j) ≤ 8)
    (hind : ∀ x y : I ⊕ J → ℝ, (∀ i, x (.inl i) = y (.inl i)) →
      ∀ j, evalInt (g j) x = evalInt (g j) y)
    (p : I ⊕ J → ℝ) (hp : ∀ j, 1 ≤ evalInt (g j) p)
    (K : ℕ) (hK : 1 ≤ K) (hK' : 400 * Fintype.card J ≤ K) :
    ∃ x : I ⊕ J → ℝ, (∀ j, 1 ≤ evalInt (g j) x) ∧ ∀ i, |x i| ≤
      ((5^Fintype.card (I ⊕ J)).factorial *
        (1 + K^(4*Fintype.card (I ⊕ J)+1))^(5^Fintype.card (I ⊕ J)) : ℕ) + 1 := by
  classical
  let y := Sum.elim (fun i => p (.inl i))
    (fun j => Real.sqrt (evalInt (g j) p - 1))
  have heval (j : J) : evalInt (g j) y = evalInt (g j) p := hind y p (fun _ => rfl) j
  have hz : evalInt (systemPolynomial g) y = 0 := by
    rw [system_eval]
    apply sum_eq_zero
    intro j _
    rw [heval]
    change (evalInt (g j) p - 1 - (Real.sqrt (evalInt (g j) p - 1))^2)^2 = 0
    rw [Real.sq_sqrt (sub_nonneg.mpr (hp j)), sub_self, zero_pow (by decide)]
  have hnon (z : I ⊕ J → ℝ) : 0 ≤ evalInt (systemPolynomial g) z := by
    rw [system_eval]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hb : 4 * mvCoeffSize (systemPolynomial g) ≤ K := by
    calc
      _ ≤ 4 * (100 * Fintype.card J) := Nat.mul_le_mul_left 4 (system_size g hsize)
      _ = 400 * Fintype.card J := by rw [← Nat.mul_assoc]
      _ ≤ K := hK'
  obtain ⟨z,hz',hb'⟩ := zero_within_radius _ (system_degree g hg) hnon hz K hK hb
  refine ⟨z,fun j => ?_,hb'⟩
  rw [system_eval] at hz'
  have hh := (sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ (univ : Finset J)) => sq_nonneg _)).mp hz'
    j (mem_univ _)
  have hm : evalInt (g j) z - 1 - (z (Sum.inr j))^2 = 0 := by
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hh
  linarith [sq_nonneg (z (Sum.inr j))]

end IntegerDrawing
