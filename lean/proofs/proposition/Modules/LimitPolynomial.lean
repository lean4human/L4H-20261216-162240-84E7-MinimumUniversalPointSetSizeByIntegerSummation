import CriticalPolynomial
import Mathlib.Analysis.Polynomial.CauchyBound

namespace IntegerDrawing

open Filter Finset Polynomial
open scoped Polynomial Topology NNReal

noncomputable def topParameterDegree (Q : (ℤ[X])[X]) : ℕ :=
  Q.support.sup fun j => (Q.coeff j).natDegree

noncomputable def topParameterPart (Q : (ℤ[X])[X]) : ℤ[X] :=
  ∑ j ∈ Q.support, monomial j ((Q.coeff j).coeff (topParameterDegree Q))

theorem coeff_topParameterPart (Q : (ℤ[X])[X]) (j : ℕ) :
    (topParameterPart Q).coeff j = (Q.coeff j).coeff (topParameterDegree Q) := by
  classical
  by_cases hj : j ∈ Q.support
  · simp [topParameterPart, coeff_monomial, hj]
  · simp [topParameterPart, coeff_monomial, hj, notMem_support_iff.mp hj]

theorem topParameterPart_ne_zero {Q : (ℤ[X])[X]} (hQ : Q ≠ 0) :
    topParameterPart Q ≠ 0 := by
  classical
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup Q.support (support_nonempty.mpr hQ)
    (fun j => (Q.coeff j).natDegree)
  intro h
  have hn := coeff_topParameterPart Q j
  have hd : topParameterDegree Q = (Q.coeff j).natDegree := he
  rw [hd, coeff_natDegree, h, coeff_zero] at hn
  exact (mem_support_iff.mp hj) (leadingCoeff_eq_zero.mp hn.symm)

theorem topParameterPart_coeff_bound (Q : (ℤ[X])[X]) (j : ℕ) :
    ((topParameterPart Q).coeff j).natAbs ≤ nestedCoeffSize Q := by
  rw [coeff_topParameterPart]
  exact (coeff_le_coeffSize Int.natAbs rfl _ _).trans
    (coeff_le_coeffSize intCoeffSize (by simp) Q j)

theorem normalized_eval (p : ℤ[X]) {d : ℕ} (hd : p.natDegree ≤ d) {t : ℝ} (ht : t ≠ 0) :
    p.eval₂ (Int.castRingHom ℝ) t / t^d =
      ∑ j ∈ range (d+1), (p.coeff j : ℝ) * (t⁻¹)^(d-j) := by
  rw [eval₂_eq_sum_range' _ (show p.natDegree < d+1 by omega), sum_div]
  apply sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by simpa using hj
  have hd' : t^d = t^(d-j) * t^j := by
    rw [← pow_add, Nat.sub_add_cancel hjd]
  rw [hd', inv_pow, Int.coe_castRingHom]
  have hpow : t^j ≠ 0 := pow_ne_zero _ ht
  field_simp

theorem normalized_eval_tendsto (p : ℤ[X]) {d : ℕ} (hd : p.natDegree ≤ d)
    (s : ℕ → ℕ) (hs : ∀ n, 0 < s n) (hsInf : Tendsto s atTop atTop) :
    Tendsto (fun n => p.eval₂ (Int.castRingHom ℝ) (s n) / (s n : ℝ)^d)
      atTop (𝓝 (p.coeff d : ℝ)) := by
  have h_inv : Tendsto (fun n => (s n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsInf)
  have hh (j : ℕ) (_hj : j ∈ range (d+1)) :
      Tendsto (fun n => (p.coeff j : ℝ) * ((s n : ℝ)⁻¹)^(d-j)) atTop
        (𝓝 ((p.coeff j : ℝ) * (0:ℝ)^(d-j))) := (h_inv.pow _).const_mul _
  have hsum := tendsto_finsetSum _ hh
  have htarget : (∑ j ∈ range (d+1), (p.coeff j : ℝ) * (0:ℝ)^(d-j)) = p.coeff d := by
    rw [sum_eq_single d]
    · simp
    · intro j hj hne
      have hlt : j < d := by have := mem_range.mp hj; omega
      rw [zero_pow (by omega), mul_zero]
    · simp
  rw [htarget] at hsum
  apply hsum.congr
  intro n
  exact (normalized_eval p hd (by exact_mod_cast (hs n).ne')).symm

theorem parameter_limit_root (Q : (ℤ[X])[X]) (s : ℕ → ℕ) (u : ℕ → ℝ) (a : ℝ)
    (hs : ∀ n, 0 < s n) (hsInf : Tendsto s atTop atTop) (hu : Tendsto u atTop (𝓝 a))
    (hroot : ∀ n,
      (Q.map (eval₂RingHom (Int.castRingHom ℝ) (s n))).eval (u n) = 0) :
    (topParameterPart Q).eval₂ (Int.castRingHom ℝ) a = 0 := by
  let d := topParameterDegree Q
  have hh (j : ℕ) (hj : j ∈ Q.support) :
      Tendsto (fun n => (Q.coeff j).eval₂ (Int.castRingHom ℝ) (s n) / (s n : ℝ)^d * (u n)^j)
        atTop (𝓝 (((Q.coeff j).coeff d : ℝ) * a^j)) :=
    by
      have hb : (Q.coeff j).natDegree ≤ d := le_sup (f := fun l => (Q.coeff l).natDegree) hj
      exact (normalized_eval_tendsto (Q.coeff j) hb s hs hsInf).mul (hu.pow j)
  have hsum := tendsto_finsetSum _ hh
  have hzero (n : ℕ) : (∑ j ∈ Q.support,
      (Q.coeff j).eval₂ (Int.castRingHom ℝ) (s n) / (s n : ℝ)^d * (u n)^j) = 0 := by
    have h := hroot n
    rw [eval_map, eval₂_eq_sum, Polynomial.sum] at h
    simp_rw [div_mul_eq_mul_div, ← sum_div]
    change (∑ j ∈ Q.support,
      (Q.coeff j).eval₂ (Int.castRingHom ℝ) (s n) * (u n)^j) = 0 at h
    rw [h, zero_div]
  rw [show (topParameterPart Q).eval₂ (Int.castRingHom ℝ) a =
      ∑ j ∈ Q.support, ((Q.coeff j).coeff d : ℝ) * a^j by
        simp [topParameterPart, d, eval₂_finsetSum, eval₂_monomial]]
  exact tendsto_nhds_unique (hsum.congr hzero) tendsto_const_nhds

theorem integral_root_bound {p : ℤ[X]} (hp : p ≠ 0) {a : ℝ}
    (hroot : p.eval₂ (Int.castRingHom ℝ) a = 0) {B : ℕ}
    (hB : ∀ j, (p.coeff j).natAbs ≤ B) : |a| ≤ B + 1 := by
  let q := p.map (Int.castRingHom ℝ)
  have hn : q ≠ 0 := by
    intro hq
    apply hp
    exact (Polynomial.map_eq_zero_iff (Int.cast_injective (α := ℝ))).mp hq
  have hr : q.IsRoot a := by simpa [IsRoot, q, eval_map] using hroot
  have hlead : 1 ≤ ‖q.leadingCoeff‖₊ := by
    have hp' : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
    have hb : 1 ≤ p.leadingCoeff.natAbs := by
      omega
    rw [show q.leadingCoeff = (p.leadingCoeff : ℝ) by
      exact leadingCoeff_map_of_injective (p := p) (f := Int.castRingHom ℝ)
        (Int.cast_injective (α := ℝ))]
    change (_ : ℝ) ≤ (_ : ℝ)
    simpa [Real.norm_eq_abs, Int.natCast_natAbs] using (show (1 : ℝ) ≤ (p.leadingCoeff.natAbs : ℝ) by exact_mod_cast hb)
  have hsup : (range q.natDegree).sup (‖q.coeff ·‖₊) ≤ (B : ℝ≥0) := by
    apply Finset.sup_le
    intro j hj
    change (_ : ℝ) ≤ (_ : ℝ)
    simpa [q, Real.norm_eq_abs, Int.natCast_natAbs] using
      (show ((p.coeff j).natAbs : ℝ) ≤ B by exact_mod_cast hB j)
  have hcb : q.cauchyBound ≤ (B : ℝ≥0) + 1 := by
    rw [cauchyBound]
    apply add_le_add_left
    exact (div_le_self (zero_le) hlead).trans hsup
  have hf : ‖a‖₊ ≤ (B : ℝ≥0) + 1 := (hr.norm_lt_cauchyBound hn).le.trans hcb
  simpa [Real.norm_eq_abs] using (show ((‖a‖₊ : ℝ≥0) : ℝ) ≤ (((B : ℝ≥0) + 1 : ℝ≥0) : ℝ) from hf)

end IntegerDrawing
