import AlgebraicMinima
import Mathlib.Analysis.Normed.Group.Bounded

namespace IntegerDrawing
open Filter Set MvPolynomial

variable {ι : Type*} [Fintype ι]

noncomputable def sixthMoment (x : ι → ℝ) : ℝ := ∑ i, x i ^ 6

theorem sixthMoment_nonneg (x : ι → ℝ) : 0 ≤ sixthMoment x :=
  Finset.sum_nonneg fun i _ => (show Even (6:ℕ) by decide).pow_nonneg (x i)

theorem abs_coord_pow_le_moment (x : ι → ℝ) (i : ι) : |x i| ^ 6 ≤ sixthMoment x := by
  rw [← abs_pow, abs_of_nonneg ((show Even (6:ℕ) by decide).pow_nonneg _)]
  exact Finset.single_le_sum (f := fun i => x i^6)
    (fun j _ => (show Even (6:ℕ) by decide).pow_nonneg (x j)) (Finset.mem_univ i)

theorem continuous_moment : Continuous (@sixthMoment ι _) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow _

theorem regularized_minimum_exists (Q : MvPolynomial ι ℤ) (hQ : ∀ x, 0 ≤ evalInt Q x)
    {ε : ℝ} (he : 0 < ε) (p : ι → ℝ) :
    ∃ x : ι → ℝ, ∀ y : ι → ℝ,
      evalInt Q x + ε * sixthMoment x ≤ evalInt Q y + ε * sixthMoment y := by
  classical
  let f : (ι → ℝ) → ℝ := fun x => evalInt Q x + ε * sixthMoment x
  have hf : Continuous f := (continuous_evalInt Q).add (continuous_const.mul continuous_moment)
  apply hf.exists_forall_le' p
  let M := max 1 (f p / ε)
  have hM : 1 ≤ M := le_max_left _ _
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ι → ℝ)).eventually_ge_atTop (M+1)] with x hx
  have hex : ∃ i, M < ‖x i‖ := by
    by_contra! h
    exact (not_lt_of_ge ((pi_norm_le_iff_of_nonneg (zero_le_one.trans hM)).mpr h))
      (lt_of_lt_of_le (lt_add_one _) hx)
  obtain ⟨i,hi⟩ := hex
  rw [Real.norm_eq_abs] at hi
  have hpow : |x i| ≤ |x i|^6 := by
    simpa only [pow_one] using pow_le_pow_right₀ (hM.trans hi.le) (show 1 ≤ (6:ℕ) by decide)
  have hbound : f p / ε ≤ sixthMoment x :=
    (le_max_right _ _).trans (hi.le.trans (hpow.trans (abs_coord_pow_le_moment x i)))
  have hn := (div_le_iff₀ he).mp hbound
  rw [mul_comm] at hn
  exact hn.trans (le_add_of_nonneg_left (hQ x))

theorem minimizer_bound {Q : MvPolynomial ι ℤ} (hQ : ∀ x, 0 ≤ evalInt Q x)
    {ε : ℝ} (he : 0 < ε) {p x : ι → ℝ} (hp : evalInt Q p = 0)
    (hmin : ∀ y, evalInt Q x + ε * sixthMoment x ≤ evalInt Q y + ε * sixthMoment y) :
    sixthMoment x ≤ sixthMoment p ∧ evalInt Q x ≤ ε * sixthMoment p := by
  have h := hmin p
  rw [hp, zero_add] at h
  exact ⟨le_of_mul_le_mul_left (le_trans (le_add_of_nonneg_left (hQ x)) h) he,
    le_trans (le_add_of_nonneg_right (mul_nonneg he.le (sixthMoment_nonneg x))) h⟩

noncomputable def momentPolynomial : MvPolynomial ι ℤ := ∑ i, X i ^ 6

theorem eval_momentPolynomial (x : ι → ℝ) : evalInt momentPolynomial x = sixthMoment x := by
  simp [momentPolynomial, evalInt, sixthMoment, eval₂_pow]

theorem eval_pderiv_momentPolynomial [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    evalInt (pderiv i (momentPolynomial : MvPolynomial ι ℤ)) x = 6 * x i ^ 5 := by
  rw [momentPolynomial, map_sum]
  simp only [evalInt, pderiv_pow, pderiv_X, Pi.single_apply, eval₂_mul, eval₂_X_pow,
    mul_one, mul_zero, Nat.cast_ofNat, mul_ite, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  change eval₂Hom (Int.castRingHom ℝ) x 6 * x i ^ 5 = 6 * x i ^ 5
  rw [map_ofNat]

theorem minimizer_system [DecidableEq ι] (Q : MvPolynomial ι ℤ) (s : ℕ) (hs : 0 < s)
    (x : ι → ℝ) (hmin : ∀ y, evalInt Q x + (1 / (6 * (s : ℝ))) * sixthMoment x ≤
      evalInt Q y + (1 / (6 * (s : ℝ))) * sixthMoment y) (i : ι) :
    x i ^ 5 = -(s : ℝ) * evalInt (pderiv i Q) x := by
  let poly := C (6 * (s : ℤ)) * Q + momentPolynomial
  have hs' : (0 : ℝ) < 6 * (s : ℝ) := by positivity
  have he (y : ι → ℝ) : evalInt poly y = (6*(s:ℝ))*evalInt Q y + sixthMoment y := by
    rw [show evalInt poly y = evalInt (C (6 * (s : ℤ)) * Q) y + evalInt momentPolynomial y from
      eval₂_add _ _, eval_momentPolynomial]
    simp only [evalInt, ← coe_eval₂Hom, map_mul, eval₂Hom_C, map_ofNat,
      Int.coe_castRingHom, Int.cast_natCast]
  have h : ∀ y, evalInt poly x ≤ evalInt poly y := by
    intro y
    rw [he, he]
    have h' := mul_le_mul_of_nonneg_left (hmin y) hs'.le
    have hfactor : 6 * (s : ℝ) * (1 / (6 * (s : ℝ))) = 1 := by field_simp
    simpa only [mul_add, ← mul_assoc, hfactor, one_mul] using h'
  have hz := gradient_zero_at_minimum poly x h i
  unfold poly at hz
  rw [map_add, pderiv_mul, pderiv_C, zero_mul, zero_add] at hz
  have hh' : (6*(s:ℝ)) * evalInt (pderiv i Q) x + 6*x i^5 = 0 := by
    rw [show evalInt (C (6 * (s : ℤ)) * pderiv i Q + pderiv i momentPolynomial) x =
      evalInt (C (6 * (s : ℤ)) * pderiv i Q) x + evalInt (pderiv i momentPolynomial) x from
        eval₂_add _ _, eval_pderiv_momentPolynomial] at hz
    simpa only [evalInt, ← coe_eval₂Hom, map_mul, eval₂Hom_C, map_ofNat,
      Int.coe_castRingHom, Int.cast_natCast] using hz
  linarith only [hh']

end IntegerDrawing
