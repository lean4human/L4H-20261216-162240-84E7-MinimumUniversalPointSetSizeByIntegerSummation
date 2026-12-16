import UniversalBridge
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Sequences

namespace IntegerDrawing
open MvPolynomial Filter

variable {ι : Type*}

noncomputable def evalInt (p : MvPolynomial ι ℤ) (x : ι → ℝ) : ℝ :=
  p.eval₂ (Int.castRingHom ℝ) x

theorem continuous_evalInt (p : MvPolynomial ι ℤ) : Continuous (evalInt p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : evalInt (C a : MvPolynomial ι ℤ) = fun _ => (a : ℝ) := by
      funext x
      rw [evalInt, eval₂_C]; rfl
    rw [h]
    exact continuous_const
  | add a b ha hb =>
    have h : evalInt (a + b) = fun x => evalInt a x + evalInt b x := by
      funext x
      simp only [evalInt, eval₂_add]
    rw [h]
    exact ha.add hb
  | mul_X p i hp =>
    have h : evalInt (p * X i) = fun x => evalInt p x * x i := by
      funext x
      simp only [evalInt, eval₂_mul, eval₂_X]
    rw [h]
    exact hp.mul (continuous_apply i)

theorem hasDerivAt_evalInt_update [DecidableEq ι] (p : MvPolynomial ι ℤ)
    (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun z => evalInt p (Function.update x i z)) (evalInt (pderiv i p) x) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [evalInt, eval₂_C, pderiv_C, eval₂_zero, Int.coe_castRingHom] using
      (hasDerivAt_const (x i) (a : ℝ))
  | add a b ha hb =>
    simpa only [evalInt, eval₂_add, map_add, Pi.add_apply] using ha.fun_add hb
  | mul_X p j hp =>
    by_cases hj : j = i
    · subst j
      simpa only [evalInt, eval₂_mul, eval₂_X, pderiv_mul, pderiv_X_self, eval₂_one,
        eval₂_add, Function.update_self, Function.update_eq_self, id_eq, Pi.mul_apply, mul_one] using hp.fun_mul (hasDerivAt_id (x i))
    · simpa only [evalInt, eval₂_mul, eval₂_X, pderiv_mul, pderiv_X_of_ne hj,
        eval₂_zero, eval₂_add, mul_zero, add_zero, Function.update_of_ne hj, Pi.mul_apply] using
        hp.fun_mul (hasDerivAt_const (x i) (x j))

theorem gradient_zero_at_minimum [DecidableEq ι] (p : MvPolynomial ι ℤ)
    (x : ι → ℝ) (hx : ∀ y, evalInt p x ≤ evalInt p y) (i : ι) :
    evalInt (pderiv i p) x = 0 := by
  have hmin : IsMinOn (fun z => evalInt p (Function.update x i z)) Set.univ (x i) := by
    intro z _
    change evalInt p (Function.update x i (x i)) ≤ _
    simpa only [Function.update_eq_self] using hx (Function.update x i z)
  exact (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hasDerivAt_evalInt_update p x i)

end IntegerDrawing
