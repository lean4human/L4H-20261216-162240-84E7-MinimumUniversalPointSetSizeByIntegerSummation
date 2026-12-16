import MonomialReduction

namespace IntegerDrawing
open Finset
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mulExp (i : ι) (a : SmallExp ι) : Exp ι :=
  fun j => liftExp a j + if j = i then 1 else 0

theorem monomial_mulExp (i : ι) (a : SmallExp ι) (x : ι → ℝ) :
    monomialValue x (mulExp i a) = x i * monomialValue x (liftExp a) := by
  simp only [monomialValue, mulExp, pow_add, prod_mul_distrib]
  rw [mul_comm]
  congr 1
  simp [Finset.mem_univ]

theorem weight_mulExp (i : ι) (a : SmallExp ι) :
    weight (mulExp i a) ≤ 4 * Fintype.card ι + 1 := by
  simp only [weight, mulExp, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have h : ∑ j : ι, liftExp a j ≤ ∑ _j : ι, 4 := by
    exact sum_le_sum fun j _ => Nat.le_of_lt_succ (a j).isLt
  simpa [mul_comm] using Nat.add_le_add_right h 1

theorem characteristic_zero (A : Matrix (SmallExp ι) (SmallExp ι) (Polynomial ℤ))
    (i : ι) (t : ℝ) (x : ι → ℝ)
    (h : ∀ a, monomialValue x (mulExp i a) =
      ∑ j : SmallExp ι, (A a j).eval₂ (Int.castRingHom ℝ) t *
        monomialValue x (liftExp j)) :
    (A.charpoly.map (Polynomial.eval₂RingHom (Int.castRingHom ℝ) t)).eval (x i) = 0 := by
  classical
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
  let v : SmallExp ι → ℝ := fun a => monomialValue x (liftExp a)
  have hv (a : SmallExp ι) :
      (((Polynomial.eval₂RingHom (Int.castRingHom ℝ) t).mapMatrix A) *ᵥ v) a =
        x i * v a := by
    simpa [v, Matrix.mulVec, dotProduct, ← monomial_mulExp] using (h a).symm
  have hz : (Matrix.scalar (SmallExp ι) (x i) -
      (Polynomial.eval₂RingHom (Int.castRingHom ℝ) t).mapMatrix A) *ᵥ v = 0 := by
    ext a
    rw [Matrix.sub_mulVec]
    change ((Matrix.scalar (SmallExp ι) (x i)) *ᵥ v) a -
      (((Polynomial.eval₂RingHom (Int.castRingHom ℝ) t).mapMatrix A) *ᵥ v) a = 0
    rw [hv]
    simp
  let a₀ : SmallExp ι := fun _ => 0
  have h₀ : v a₀ = 1 := by simp [v, a₀, liftExp, monomialValue]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz (i := a₀)
  rw [h₀]
  exact one_mem _

end IntegerDrawing

namespace IntegerDrawing
open Finset Polynomial
open scoped Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable abbrev nestedCoeffSize : (ℤ[X])[X] → ℕ := coeffSize intCoeffSize

theorem nestedCoeffSize_scalar (a : ℤ[X]) :
    nestedCoeffSize (C a) = intCoeffSize a :=
  coeffSize_monomial intCoeffSize (by simp) 0 a

theorem nestedCoeffSize_X : nestedCoeffSize (X : (ℤ[X])[X]) = 1 := by
  rw [← monomial_one_one_eq_X]
  exact (coeffSize_monomial intCoeffSize (by simp) 1 1).trans intCoeffSize_one

theorem nestedCoeffSize_prod {J : Type*} (s : Finset J) (p : J → (ℤ[X])[X]) :
    nestedCoeffSize (∏ i ∈ s, p i) ≤ ∏ i ∈ s, nestedCoeffSize (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (nestedCoeffSize_scalar 1).le
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (coeffSize_mul intCoeffSize (by simp) intCoeffSize_add intCoeffSize_mul _ _).trans
      (Nat.mul_le_mul_left _ ih)

theorem charpoly_size {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J (ℤ[X])) (C₀ : ℕ) (h : ∀ i j, intCoeffSize (A i j) ≤ C₀) :
    nestedCoeffSize A.charpoly ≤ (Fintype.card J).factorial * (1 + C₀) ^ Fintype.card J := by
  classical
  have hentry (i j : J) : nestedCoeffSize (A.charmatrix i j) ≤ 1+C₀ := by
    rw [Matrix.charmatrix, Matrix.sub_apply, sub_eq_add_neg]
    refine (coeffSize_add intCoeffSize (by simp) intCoeffSize_add _ _).trans ?_
    rw [coeffSize_neg intCoeffSize intCoeffSize_neg]
    apply Nat.add_le_add
    · by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij, nestedCoeffSize_X]
    · simpa [nestedCoeffSize_scalar] using h i j
  rw [Matrix.charpoly, Matrix.det_apply']
  refine (coeffSize_sum intCoeffSize (by simp) intCoeffSize_add _ _).trans ?_
  have hs (g : Equiv.Perm J) :
      (Equiv.Perm.sign g : (ℤ[X])[X]) = 1 ∨
      (Equiv.Perm.sign g : (ℤ[X])[X]) = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h' | h'
    · left
      simp [h']
    · right
      simp [h']
  have hprod (g : Equiv.Perm J) :
      nestedCoeffSize ((Equiv.Perm.sign g : (ℤ[X])[X]) * ∏ i, A.charmatrix (g i) i) ≤
        (1+C₀)^Fintype.card J := by
    have hbound := (nestedCoeffSize_prod univ fun i => A.charmatrix (g i) i).trans
      (prod_le_prod (fun i (_ : i ∈ (univ : Finset J)) => hentry (g i) i))
    simp only [prod_const, card_univ] at hbound
    rcases hs g with he | he
    · simpa [he] using hbound
    · rw [he]
      have hneg (q : (ℤ[X])[X]) : (-1 : (ℤ[X])[X]) * q = -q := by
        exact neg_one_mul q
      rw [hneg]
      exact le_trans (coeffSize_neg intCoeffSize intCoeffSize_neg _).le hbound
  calc
    _ ≤ ∑ _g : Equiv.Perm J, (1+C₀) ^ Fintype.card J :=
      sum_le_sum fun g _ => hprod g
    _ = _ := by simp [Fintype.card_perm]

theorem critical_polynomial (P : ι → Finset (Exp ι)) (coeff : ι → Exp ι → ℤ)
    (hdeg : ∀ i b, b ∈ P i → weight b ≤ 3) (K : ℕ) (hK : 1 ≤ K)
    (hcoeff : ∀ i, ∑ b ∈ P i, (coeff i b).natAbs ≤ K) (i : ι) :
    ∃ Q : (ℤ[X])[X], Q ≠ 0 ∧
      nestedCoeffSize Q ≤ (5^Fintype.card ι).factorial *
        (1 + K^(4*Fintype.card ι+1))^(5^Fintype.card ι) ∧
      ∀ (t : ℝ) (x : ι → ℝ),
        (∀ j, x j ^ 5 = t * ∑ b ∈ P j, (coeff j b : ℝ) * monomialValue x b) →
        (Q.map (Polynomial.eval₂RingHom (Int.castRingHom ℝ) t)).eval (x i) = 0 := by
  classical
  choose A hA heval using fun a => has_small_representation P coeff hdeg K hK hcoeff (mulExp i a)
  let M : Matrix (SmallExp ι) (SmallExp ι) (ℤ[X]) := Matrix.of A
  refine ⟨M.charpoly, M.charpoly_monic.ne_zero, ?_, ?_⟩
  · have h := charpoly_size M _ fun a b => (hA a b).trans
      (Nat.pow_le_pow_right (by omega) (weight_mulExp i a))
    simpa [SmallExp, Fintype.card_fun] using h
  · intro t x hx
    exact characteristic_zero M i t x fun a => heval a t x hx

end IntegerDrawing
