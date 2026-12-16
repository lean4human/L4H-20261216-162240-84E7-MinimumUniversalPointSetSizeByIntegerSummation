import OpenDrawing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

namespace IntegerDrawing

noncomputable def parabola {m : ℕ} (i : Fin m) : Pt45 :=
  WithLp.toLp 2 ![(i.val : ℝ), (i.val : ℝ)^2]

theorem parabola_orientation {m : ℕ} (i j k : Fin m) :
    orientation (parabola i) (parabola j) (parabola k) =
      ((j.val : ℝ)-(i.val : ℝ)) * ((k.val : ℝ)-(i.val : ℝ)) *
        ((k.val : ℝ)-(j.val : ℝ)) := by
  unfold orientation
  change ((j.val : ℝ) - i.val) * ((k.val : ℝ)^2 - (i.val : ℝ)^2) -
      ((j.val : ℝ)^2 - (i.val : ℝ)^2) * ((k.val : ℝ) - i.val) = _
  ring

theorem parabola_orientation_ne {m : ℕ} {i j k : Fin m} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : orientation (parabola i) (parabola j) (parabola k) ≠ 0 := by
  rw [parabola_orientation]
  have h (i j : Fin m) (hn : i ≠ j) : (i.val : ℝ) - j.val ≠ 0 := by
    intro he
    exact hn (Fin.ext (by exact_mod_cast sub_eq_zero.mp he))
  exact mul_ne_zero (mul_ne_zero (h j i hij.symm) (h k i hik.symm)) (h k j hjk.symm)

open Polynomial

noncomputable def detAlong (p q r u v w : Pt45) : ℝ[X] :=
  let x (a b : Pt45) (i : Fin 2) : ℝ[X] := C (a i) + C (b i) * X
  (x q v 0 - x p u 0) * (x r w 1 - x p u 1) -
  (x q v 1 - x p u 1) * (x r w 0 - x p u 0)

theorem eval_detAlong (p q r u v w : Pt45) (t : ℝ) :
    (detAlong p q r u v w).eval t = orientation (p+t • u) (q+t • v) (r+t • w) := by
  simp only [detAlong, eval_sub, eval_add, eval_mul, eval_C, eval_X, orientation,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_comm t]

theorem detAlong_ne {p q r u v w : Pt45} (hn : orientation u v w ≠ 0) :
    detAlong p q r u v w ≠ 0 := by
  intro h
  have hf (t : ℝ) : (detAlong p q r u v w).eval t = 0 := by rw [h, eval_zero]
  have h₀ := hf 0
  have h₁ := hf 1
  have h₂ := hf (-1)
  rw [eval_detAlong] at h₀ h₁ h₂
  simp only [zero_smul, add_zero] at h₀
  simp only [one_smul] at h₁
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h₂
  apply hn
  unfold orientation at *
  simp only [PiLp.add_apply, PiLp.sub_apply] at h₁ h₂
  linear_combination (h₁ + h₂ - 2 * h₀) / 2

theorem dense_generic {m : ℕ} (U : Set (Fin m → Pt45)) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ p ∈ U, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orientation (p i) (p j) (p k) ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := hne
  let path (t : ℝ) (i : Fin m) := p i + t • parabola i
  have hc : Continuous path :=
    continuous_pi (fun i => continuous_const.add (continuous_id.smul continuous_const))
  have hpre := ho.preimage hc
  have h₀ : (0 : ℝ) ∈ path ⁻¹' U := by
    change path 0 ∈ U
    have he : path 0 = p := by funext i; simp [path]
    rwa [he]
  obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hpre.mem_nhds h₀)
  let triples := { a : Fin m × Fin m × Fin m //
    a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2 }
  let polynomial (a : triples) :=
    detAlong (p a.1.1) (p a.1.2.1) (p a.1.2.2)
      (parabola a.1.1) (parabola a.1.2.1) (parabola a.1.2.2)
  let bad := ⋃ a : triples, {t : ℝ | (polynomial a).IsRoot t}
  have hbad : bad.Finite := Set.finite_iUnion fun a =>
    finite_setOfPred_isRoot (detAlong_ne
      (parabola_orientation_ne a.2.1 a.2.2.1 a.2.2.2))
  obtain ⟨t, ht, htb⟩ := (Set.Ioo_infinite (hl.trans hu)).exists_notMem_finite hbad
  refine ⟨path t, hlu ht, fun i j k hij hik hjk hz => htb ?_⟩
  refine Set.mem_iUnion.mpr ⟨⟨(i,j,k),hij,hik,hjk⟩, ?_⟩
  change (detAlong (p i) (p j) (p k) (parabola i) (parabola j) (parabola k)).eval t = 0
  rwa [eval_detAlong]

end IntegerDrawing
