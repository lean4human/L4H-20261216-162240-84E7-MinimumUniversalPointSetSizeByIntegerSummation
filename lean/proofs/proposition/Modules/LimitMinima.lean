import Minimizers

namespace IntegerDrawing
open Filter Set MvPolynomial
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- It suffices to bound subsequential limits of critical points to bound a
    zero. The perturbation term already supplies compactness for this sequence. -/
theorem zero_of_limit_bound [DecidableEq ι]
    (Q : MvPolynomial ι ℤ) (hQ : ∀ x, 0 ≤ evalInt Q x)
    {p : ι → ℝ} (hp : evalInt Q p = 0) (B : ℝ)
    (hcrit : ∀ (s : ℕ → ℕ) (y : ℕ → ι → ℝ) (x : ι → ℝ),
      (∀ n, 0 < s n) → Tendsto s atTop atTop → Tendsto y atTop (𝓝 x) →
      (∀ n i, y n i ^ 5 = -(s n : ℝ) * evalInt (pderiv i Q) (y n)) →
      ∀ i, |x i| ≤ B) :
    ∃ x : ι → ℝ, evalInt Q x = 0 ∧ ∀ i, |x i| ≤ B := by
  classical
  let e (n : ℕ) : ℝ := 1 / (6 * ((n+1 : ℕ) : ℝ))
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  choose y hy using fun n => regularized_minimum_exists Q hQ (he n) p
  have hyb (n) := minimizer_bound hQ (he n) hp (hy n)
  let R := max 1 (sixthMoment p)
  let box : Set (ι → ℝ) := {x | ∀ i, x i ∈ Icc (-R) R}
  have hc : IsCompact box := isCompact_pi_infinite fun _ => isCompact_Icc
  have hybox (n) : y n ∈ box := by
    intro i
    apply abs_le.mp
    by_contra! hn
    have HR : 1 ≤ R := le_max_left _ _
    have hpow : |y n i| ≤ |y n i|^6 := by
      simpa only [pow_one] using pow_le_pow_right₀ (HR.trans hn.le) (show 1 ≤ (6:ℕ) by decide)
    exact (not_lt_of_ge ((hpow.trans (abs_coord_pow_le_moment _ i)).trans
      ((hyb n).1.trans (le_max_right _ _)))) hn
  obtain ⟨x,hx,φ,hφ,hlim⟩ := hc.tendsto_subseq hybox
  obtain hB := hcrit (fun n => φ n+1) (y ∘ φ) x (fun n => Nat.succ_pos _)
    ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop) hlim
    (fun n i => minimizer_system Q _ (Nat.succ_pos _) _ (hy (φ n)) i)
  refine ⟨x, le_antisymm ?_ (hQ x), hB⟩
  have h₁ : Tendsto (fun n => evalInt Q (y (φ n))) atTop (𝓝 (evalInt Q x)) :=
    (continuous_evalInt Q).continuousAt.tendsto.comp hlim
  have hden : Tendsto (fun n : ℕ => (6 : ℝ) * (↑n + 1)) atTop atTop := by
    have hc : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [Nat.cast_add, Nat.cast_one] using hc.const_mul_atTop (show 0 < (6 : ℝ) by norm_num)
  have he' : Tendsto e atTop (𝓝 0) := by
    have heq : e = (fun r : ℝ => r⁻¹) ∘ (fun n : ℕ => (6 : ℝ) * (↑n + 1)) := by
      funext n
      simp only [e, Nat.cast_add, Nat.cast_one, one_div, Function.comp_apply]
    rw [heq]
    exact tendsto_inv_atTop_zero.comp hden
  have h₂ : Tendsto (fun n => e (φ n) * sixthMoment p) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply] using (he'.comp hφ.tendsto_atTop).mul_const (sixthMoment p)
  exact le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun n => (hyb (φ n)).2)

end IntegerDrawing
