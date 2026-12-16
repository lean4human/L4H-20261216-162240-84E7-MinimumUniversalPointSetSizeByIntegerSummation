import LimitMinima
import CoeffSize
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace IntegerDrawing
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Exp (ι : Type*) := ι → ℕ
abbrev SmallExp (ι : Type*) := ι → Fin 5

def weight (a : Exp ι) : ℕ := ∑ i, a i

def monomialValue (x : ι → ℝ) (a : Exp ι) : ℝ := ∏ i, x i ^ a i

def liftExp (a : SmallExp ι) : Exp ι := fun i => (a i).val

def reducedExp (a b : Exp ι) (i : ι) : Exp ι :=
  fun j => a j - (if j = i then 5 else 0) + b j

omit [Fintype ι] in
theorem reducedExp_apply (a b : Exp ι) (i j : ι) :
    reducedExp a b i j = a j - (if j = i then 5 else 0) + b j := by
  rfl

theorem weight_reducedExp (a b : Exp ι) (i : ι) (hi : 5 ≤ a i) :
    weight (reducedExp a b i) + 5 = weight a + weight b := by
  simp only [weight, reducedExp_apply, sum_add_distrib]
  have he : (∑ j : ι, (a j - if j = i then 5 else 0)) + 5 = ∑ j : ι, a j := by
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ a (mem_univ i)]
    have h : (∑ j ∈ univ.erase i, (a j - if j = i then 5 else 0)) =
        ∑ j ∈ univ.erase i, a j := by
      exact sum_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
    rw [h]
    simp only [ite_true, add_assoc, Nat.sub_add_cancel hi]
  omega

theorem reducedExp_value (a b : Exp ι) (i : ι) (hi : 5 ≤ a i) (x : ι → ℝ) :
    x i ^ 5 * monomialValue x (reducedExp a b i) =
      monomialValue x a * monomialValue x b := by
  let c : Exp ι := fun j => a j - (if j = i then 5 else 0)
  have he : monomialValue x (reducedExp a b i) = monomialValue x c * monomialValue x b := by
    simp only [monomialValue, reducedExp_apply, c, pow_add, prod_mul_distrib]
  rw [he, ← mul_assoc]
  congr 1
  unfold monomialValue
  rw [← mul_prod_erase univ (fun j => x j ^ c j) (mem_univ i),
      ← mul_prod_erase univ (fun j => x j ^ a j) (mem_univ i), ← mul_assoc]
  have hprod : (∏ j ∈ univ.erase i, x j ^ c j) = ∏ j ∈ univ.erase i, x j ^ a j := by
    exact prod_congr rfl fun j hj => by simp [c, ne_of_mem_erase hj]
  rw [hprod, ← pow_add]
  congr 2
  simp only [c, ite_true]
  omega

end IntegerDrawing

namespace IntegerDrawing
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem has_small_representation (P : ι → Finset (Exp ι)) (coeff : ι → Exp ι → ℤ)
    (hdeg : ∀ i b, b ∈ P i → weight b ≤ 3) (K : ℕ) (hK : 1 ≤ K)
    (hcoeff : ∀ i, ∑ b ∈ P i, (coeff i b).natAbs ≤ K) (a : Exp ι) :
    ∃ row : SmallExp ι → Polynomial ℤ,
      (∀ j, intCoeffSize (row j) ≤ K ^ weight a) ∧ ∀ (t : ℝ) (x : ι → ℝ),
      (∀ i, x i ^ 5 = t * ∑ b ∈ P i, (coeff i b : ℝ) * monomialValue x b) →
      monomialValue x a =
        ∑ j : SmallExp ι, (row j).eval₂ (Int.castRingHom ℝ) t * monomialValue x (liftExp j) := by
  classical
  induction hW : weight a using Nat.strong_induction_on generalizing a with
  | h W ih =>
    by_cases ha : ∀ i, a i < 5
    · let s : SmallExp ι := fun i => ⟨a i,ha i⟩
      have hs : liftExp s = a := rfl
      refine ⟨fun j => if j = s then 1 else 0, ?_, fun t x _ => ?_⟩
      · intro j
        dsimp only
        split_ifs
        · simpa only [intCoeffSize_one] using Nat.one_le_pow W K hK
        · simp [intCoeffSize, coeffSize_zero]
      have h (j : SmallExp ι) :
          (if j = s then (1 : Polynomial ℤ) else 0).eval₂ (Int.castRingHom ℝ) t =
          if j = s then (1 : ℝ) else 0 := by
        split_ifs <;> simp
      simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, hs]
    · push Not at ha
      obtain ⟨i,hi⟩ := ha
      have hlt (b : P i) : weight (reducedExp a b i) < W := by
        have hh := weight_reducedExp a b i hi
        have hd := hdeg i b b.2
        omega
      choose rows hsize hrows using fun b : P i => ih _ (hlt b) (reducedExp a b i) rfl
      use fun j => Polynomial.X * ∑ b : P i, Polynomial.C (coeff i b) * rows b j
      constructor
      · intro j
        have hWpos : 0 < W := by
          have h : a i ≤ weight a :=
            single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
          omega
        calc
          _ ≤ intCoeffSize (∑ b : P i, Polynomial.C (coeff i b) * rows b j) := by
            simpa only [intCoeffSize_X, one_mul] using intCoeffSize_mul Polynomial.X _
          _ ≤ ∑ b : P i, intCoeffSize (Polynomial.C (coeff i b) * rows b j) :=
            coeffSize_sum _ rfl Int.natAbs_add_le _ _
          _ ≤ ∑ b : P i, (coeff i b).natAbs * K ^ (W-1) := by
            apply sum_le_sum
            intro b _
            apply (intCoeffSize_mul _ _).trans
            rw [intCoeffSize_C]
            apply Nat.mul_le_mul_left
            exact (hsize b j).trans (Nat.pow_le_pow_right (by omega) (by have := hlt b; omega))
          _ ≤ K ^ W := by
            rw [← sum_mul, ← Finset.attach_eq_univ,
              Finset.sum_attach (P i) (fun b : Exp ι => (coeff i b).natAbs)]
            calc
              _ ≤ K * K ^ (W-1) := Nat.mul_le_mul_right _ (hcoeff i)
              _ = K ^ W := by
                conv_rhs => rw [show W = (W-1)+1 by omega]
                rw [pow_succ']
      · intro t x hx
        calc
          _ = ∑ b : P i, t * (coeff i b : ℝ) * monomialValue x (reducedExp a b i) := by
            have hattach : (∑ b : P i, t * (coeff i b : ℝ) *
                monomialValue x (reducedExp a b i)) =
                ∑ b ∈ P i, t * (coeff i b : ℝ) * monomialValue x (reducedExp a b i) :=
              by
                rw [← Finset.attach_eq_univ]
                exact Finset.sum_attach (P i) (fun b : Exp ι =>
                  t * (coeff i b : ℝ) * monomialValue x (reducedExp a b i))
            rw [hattach]
            calc
              monomialValue x a = (∏ j ∈ univ.erase i, x j ^ a j) * x i ^ (a i - 5) * x i ^ 5 := by
                unfold monomialValue
                rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi, prod_erase_mul _ _ (mem_univ i)]
              _ = _ := by
                rw [hx i, mul_assoc, mul_sum, mul_sum, mul_sum]
                apply sum_congr rfl
                intro b hb
                have hp : reducedExp a b i i = a i - 5 + b i := by
                  simp [reducedExp_apply]
                have hprod : (∏ j ∈ univ.erase i, x j ^ reducedExp a b i j) =
                  (∏ j ∈ univ.erase i, x j ^ a j) * (∏ j ∈ univ.erase i, x j ^ b j) := by
                  simp only [← prod_mul_distrib]
                  exact prod_congr rfl fun j hj => by
                    simp [reducedExp_apply, ne_of_mem_erase hj, pow_add]
                unfold monomialValue
                rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ (mem_univ i),
                  hprod, hp, pow_add]
                ring
          _ = _ := by
            simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
              Polynomial.eval₂_finsetSum, Int.coe_castRingHom]
            simp_rw [hrows _ t x hx, mul_sum, sum_mul]
            rw [sum_comm]
            apply sum_congr rfl
            intro j hj
            apply sum_congr rfl
            intro b hb
            ring

end IntegerDrawing
