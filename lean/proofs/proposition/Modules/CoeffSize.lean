import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic

namespace IntegerDrawing
open Finset Polynomial
open scoped Polynomial

section
variable {A : Type*} [Ring A]
variable (size : A → ℕ)

/-- Sum of coefficient sizes with respect to the given size on the coefficient ring. -/
def coeffSize (p : A[X]) : ℕ := ∑ i ∈ p.support, size (p.coeff i)

theorem coeffSize_on (h₀ : size 0 = 0) {p : A[X]} {s : Finset ℕ}
    (h : p.support ⊆ s) : coeffSize size p = ∑ i ∈ s, size (p.coeff i) := by
  apply sum_subset h
  intro i _ hi
  rw [notMem_support_iff.mp hi, h₀]

theorem coeff_le_coeffSize (h₀ : size 0 = 0) (p : A[X]) (i : ℕ) :
    size (p.coeff i) ≤ coeffSize size p := by
  by_cases hi : i ∈ p.support
  · exact single_le_sum (f := fun j => size (p.coeff j)) (fun _ _ => Nat.zero_le _) hi
  · rw [notMem_support_iff.mp hi, h₀]
    exact Nat.zero_le _

@[simp] theorem coeffSize_zero : coeffSize size (0 : A[X]) = 0 := by
  simp [coeffSize]

theorem coeffSize_add (h₀ : size 0 = 0) (hadd : ∀ a b, size (a+b) ≤ size a + size b)
    (p q : A[X]) : coeffSize size (p+q) ≤ coeffSize size p + coeffSize size q := by
  classical
  rw [coeffSize_on size h₀ (support_add (p := p) (q := q)),
    coeffSize_on size h₀ (s := p.support ∪ q.support) subset_union_left,
    coeffSize_on size h₀ (s := p.support ∪ q.support) subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; apply hadd

theorem coeffSize_monomial (h₀ : size 0 = 0) (i : ℕ) (a : A) :
    coeffSize size (monomial i a) = size a := by
  classical
  rw [coeffSize_on size h₀ (support_monomial_subset i a), sum_singleton, coeff_monomial_same]

theorem coeffSize_sum {I : Type*} (h₀ : size 0 = 0)
    (hadd : ∀ a b, size (a+b) ≤ size a + size b)
    (s : Finset I) (p : I → A[X]) : coeffSize size (∑ i ∈ s, p i) ≤
      ∑ i ∈ s, coeffSize size (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (coeffSize_add size h₀ hadd _ _).trans (Nat.add_le_add_left ih _)

theorem coeffSize_neg (hneg : ∀ a, size (-a) = size a) (p : A[X]) :
    coeffSize size (-p) = coeffSize size p := by
  simp only [coeffSize, support_neg, coeff_neg, hneg]

theorem coeffSize_mul (h₀ : size 0 = 0) (hadd : ∀ a b, size (a+b) ≤ size a + size b)
    (hmul : ∀ a b, size (a*b) ≤ size a * size b) (p q : A[X]) :
    coeffSize size (p*q) ≤ coeffSize size p * coeffSize size q := by
  classical
  have h (r : A[X]) : r = ∑ i ∈ r.support, monomial i (r.coeff i) := by
    exact (sum_monomial_eq r).symm
  conv_lhs => rw [h p, h q]
  simp only [sum_mul, mul_sum, monomial_mul_monomial]
  refine (coeffSize_sum size h₀ hadd _ _).trans ?_
  unfold coeffSize
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  refine (coeffSize_sum size h₀ hadd _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [coeffSize_monomial size h₀]
  exact hmul _ _

end

abbrev intCoeffSize : ℤ[X] → ℕ := coeffSize Int.natAbs

theorem intCoeffSize_add (p q : ℤ[X]) :
    intCoeffSize (p+q) ≤ intCoeffSize p + intCoeffSize q :=
  coeffSize_add _ rfl Int.natAbs_add_le p q

theorem intCoeffSize_mul (p q : ℤ[X]) :
    intCoeffSize (p*q) ≤ intCoeffSize p * intCoeffSize q :=
  coeffSize_mul _ rfl Int.natAbs_add_le (fun a b => (Int.natAbs_mul a b).le) p q

@[simp] theorem intCoeffSize_neg (p : ℤ[X]) : intCoeffSize (-p) = intCoeffSize p :=
  coeffSize_neg _ Int.natAbs_neg p

@[simp] theorem intCoeffSize_C (a : ℤ) : intCoeffSize (C a) = a.natAbs :=
  coeffSize_monomial _ rfl _ _

@[simp] theorem intCoeffSize_X : intCoeffSize (X : ℤ[X]) = 1 := by
  rw [← monomial_one_one_eq_X]
  exact coeffSize_monomial Int.natAbs rfl 1 1

@[simp] theorem intCoeffSize_one : intCoeffSize (1 : ℤ[X]) = 1 := intCoeffSize_C 1

end IntegerDrawing
