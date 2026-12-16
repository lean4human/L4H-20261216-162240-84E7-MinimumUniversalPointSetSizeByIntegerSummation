import SquareSystem

namespace IntegerDrawing
open Finset MvPolynomial

abbrev PairIndex (m : ℕ) := {a : Fin m × Fin m // a.1 ≠ a.2}
abbrev TripleIndex (m : ℕ) :=
  {a : Fin m × Fin m × Fin m // a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2}
abbrev ConstraintIndex (m : ℕ) := PairIndex m ⊕ TripleIndex m
abbrev DrawingVars (m : ℕ) := (Fin m × Fin 2) ⊕ ConstraintIndex m

def drawingPoint {m : ℕ} (x : DrawingVars m → ℝ) (i : Fin m) : Pt45 :=
  WithLp.toLp 2 (fun d : Fin 2 => x (.inl (i,d)))

noncomputable def coordDiff {m : ℕ} (i j : Fin m) (d : Fin 2) :
    MvPolynomial (DrawingVars m) ℤ :=
  X (.inl (i,d)) - X (.inl (j,d))

noncomputable def determinantPoly {m : ℕ} (i j k : Fin m) :
    MvPolynomial (DrawingVars m) ℤ :=
  coordDiff j i 0 * coordDiff k i 1 - coordDiff j i 1 * coordDiff k i 0

theorem eval_coordDiff {m : ℕ} (i j : Fin m) (d : Fin 2) (x : DrawingVars m → ℝ) :
    evalInt (coordDiff i j d) x = drawingPoint x i d - drawingPoint x j d := by
  simp only [evalInt, coordDiff, eval₂_sub, eval₂_X]
  rfl

theorem eval_determinantPoly {m : ℕ} (i j k : Fin m) (x : DrawingVars m → ℝ) :
    evalInt (determinantPoly i j k) x =
      orientation (drawingPoint x i) (drawingPoint x j) (drawingPoint x k) := by
  change evalInt (coordDiff j i 0 * coordDiff k i 1 - coordDiff j i 1 * coordDiff k i 0) x = _
  rw [show ∀ a b : MvPolynomial (DrawingVars m) ℤ, evalInt (a-b) x = evalInt a x - evalInt b x by
    intro a b; simp only [evalInt, eval₂_sub]]
  simp_rw [show ∀ a b : MvPolynomial (DrawingVars m) ℤ, evalInt (a*b) x = evalInt a x * evalInt b x by
    intro a b; simp only [evalInt, eval₂_mul], eval_coordDiff]
  rfl

theorem coordDiff_degree {m : ℕ} (i j : Fin m) (d : Fin 2) :
    (coordDiff i j d).totalDegree ≤ 1 :=
  (totalDegree_sub_le _ _).trans (by simp [totalDegree_X])

theorem coordDiff_size {m : ℕ} (i j : Fin m) (d : Fin 2) :
    mvCoeffSize (coordDiff i j d) ≤ 2 := by
  classical
  exact (mvCoeffSize_sub _ _).trans (by simp [mvCoeffSize_X])

theorem determinantPoly_degree {m : ℕ} (i j k : Fin m) :
    (determinantPoly i j k).totalDegree ≤ 2 := by
  apply (totalDegree_sub_le _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (coordDiff_degree j i 0) (coordDiff_degree k i 1))
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (coordDiff_degree j i 1) (coordDiff_degree k i 0))

theorem determinantPoly_size {m : ℕ} (i j k : Fin m) :
    mvCoeffSize (determinantPoly i j k) ≤ 8 := by
  classical
  apply (mvCoeffSize_sub _ _).trans
  apply Nat.add_le_add (b := 4) (d := 4)
  · exact (mvCoeffSize_mul _ _).trans (Nat.mul_le_mul (coordDiff_size j i 0) (coordDiff_size k i 1))
  · exact (mvCoeffSize_mul _ _).trans (Nat.mul_le_mul (coordDiff_size j i 1) (coordDiff_size k i 0))

theorem variable_count (m : ℕ) :
    Fintype.card (DrawingVars m) ≤ 2*m + m*m + m*m*m := by
  have h₁ : Fintype.card (PairIndex m) ≤ Fintype.card (Fin m × Fin m) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have h₂ : Fintype.card (TripleIndex m) ≤ Fintype.card (Fin m × Fin m × Fin m) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [Fintype.card_prod, Fintype.card_fin] at h₁ h₂
  simp only [DrawingVars, ConstraintIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [Nat.mul_comm m 2, Nat.mul_assoc m m m]
  omega

theorem constraint_count (m : ℕ) :
    Fintype.card (ConstraintIndex m) ≤ m*m + m*m*m := by
  have h := variable_count m
  simp only [DrawingVars, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  rw [Nat.mul_comm m 2] at h
  simp only [ConstraintIndex, Fintype.card_sum]
  omega

theorem same_sign_under_margin {a b : ℝ}
    (h : 1 ≤ if 0 ≤ a then b else -b) :
    1 ≤ |b| ∧ ((0 < b ↔ 0 < a) ∧ (b < 0 ↔ a < 0)) ∨ a = 0 := by
  by_cases ha₀ : a = 0
  · exact Or.inr ha₀
  left
  by_cases ha : 0 ≤ a
  · rw [ite_eq_left ha] at h
    have hb : 0 < b := by linarith
    exact ⟨by rwa [abs_of_pos hb], iff_of_true hb (lt_of_le_of_ne ha (Ne.symm ha₀)),
      iff_of_false (not_lt.mpr hb.le) (not_lt.mpr ha)⟩
  · rw [ite_eq_right ha] at h
    have hb : b < 0 := by linarith
    exact ⟨by rwa [abs_of_neg hb], iff_of_false (not_lt.mpr hb.le) (not_lt_of_ge (lt_of_not_ge ha).le),
      iff_of_true hb (lt_of_not_ge ha)⟩

theorem bounded_margin_realization {m : ℕ} (p : Fin m → Pt45)
    (hp : ∀ i j, i ≠ j → ∃ d : Fin 2, 1 ≤ |p i d - p j d|)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1 ≤ |orientation (p i) (p j) (p k)|)
    (K : ℕ) (hK : 1 ≤ K) (hK' : 400 * (m*m + m*m*m) ≤ K) :
    ∃ q : Fin m → Pt45,
      (∀ i d, |q i d| ≤ ((5^Fintype.card (DrawingVars m)).factorial *
        (1 + K^(4*Fintype.card (DrawingVars m)+1))^(5^Fintype.card (DrawingVars m)) : ℕ) + 1) ∧
      (∀ i j, i ≠ j → ∃ d : Fin 2, 1 ≤ |q i d - q j d|) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1 ≤ |orientation (q i) (q j) (q k)|) ∧
      SameOrientation q p := by
  classical
  let y : DrawingVars m → ℝ := Sum.elim (fun a => p a.1 a.2) (fun _ => 0)
  have hy : drawingPoint y = p := by
    funext i
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext d
    rfl
  let d (a : PairIndex m) := (hp a.1.1 a.1.2 a.2).choose
  let base : ConstraintIndex m → MvPolynomial (DrawingVars m) ℤ :=
    Sum.elim (fun a => coordDiff a.1.1 a.1.2 (d a))
      (fun a => determinantPoly a.1.1 a.1.2.1 a.1.2.2)
  let g (a : ConstraintIndex m) :=
    if 0 ≤ evalInt (base a) y then base a else -base a
  have hdeg (a : ConstraintIndex m) : (base a).totalDegree ≤ 2 := by
    cases a with
    | inl a => exact (coordDiff_degree _ _ _).trans (by decide)
    | inr a => exact determinantPoly_degree _ _ _
  have hsz (a : ConstraintIndex m) : mvCoeffSize (base a) ≤ 8 := by
    cases a with
    | inl a => exact (coordDiff_size _ _ _).trans (by decide)
    | inr a => exact determinantPoly_size _ _ _
  have heval (a : ConstraintIndex m) (x : DrawingVars m → ℝ) :
      evalInt (g a) x = if 0 ≤ evalInt (base a) y then evalInt (base a) x
        else -evalInt (base a) x := by
    dsimp only [g]
    split_ifs <;> simp only [evalInt, eval₂_neg]
  have hnorm (a : ConstraintIndex m) : 1 ≤ |evalInt (base a) y| := by
    cases a with
    | inl a =>
      change 1 ≤ |evalInt (coordDiff _ _ _) y|
      rw [eval_coordDiff, hy]
      exact (hp a.1.1 a.1.2 a.2).choose_spec
    | inr a =>
      change 1 ≤ |evalInt (determinantPoly _ _ _) y|
      rw [eval_determinantPoly, hy]
      exact ht _ _ _ a.2.1 a.2.2.1 a.2.2.2
  have hb (x x' : DrawingVars m → ℝ) (hx : ∀ i, x (.inl i) = x' (.inl i))
      (a : ConstraintIndex m) : evalInt (base a) x = evalInt (base a) x' := by
    have he : drawingPoint x = drawingPoint x' := by
      funext i
      apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
      funext j
      exact hx (i,j)
    cases a with
    | inl a =>
      change evalInt (coordDiff _ _ _) x = evalInt (coordDiff _ _ _) x'
      rw [eval_coordDiff, eval_coordDiff, he]
    | inr a =>
      change evalInt (determinantPoly _ _ _) x = evalInt (determinantPoly _ _ _) x'
      rw [eval_determinantPoly, eval_determinantPoly, he]
  obtain ⟨x,hx,hR⟩ := bounded_inequalities g
    (fun a => by dsimp only [g]; split_ifs <;> simpa only [totalDegree_neg] using hdeg a)
    (fun a => by dsimp only [g]; split_ifs <;> simpa only [mvCoeffSize_neg] using hsz a)
    (fun x x' hx a => by rw [heval, heval, hb x x' hx a])
    y (fun a => by
      rw [heval]
      have hn := hnorm a
      by_cases h : 0 ≤ evalInt (base a) y
      · rwa [ite_eq_left h, ← abs_of_nonneg h]
      · rwa [ite_eq_right h, ← abs_of_neg (lt_of_not_ge h)]) K hK
    ((Nat.mul_le_mul_left 400 (constraint_count m)).trans hK')
  let q := drawingPoint x
  have hq (a : ConstraintIndex m) :
      1 ≤ |evalInt (base a) x| ∧
        (0 < evalInt (base a) x ↔ 0 < evalInt (base a) y) ∧
        (evalInt (base a) x < 0 ↔ evalInt (base a) y < 0) := by
    have h := hx a
    rw [heval] at h
    refine (same_sign_under_margin h).resolve_right ?_
    intro h0
    have hh := hnorm a
    rw [h0, abs_zero] at hh
    norm_num at hh
  have ht' (i j k : Fin m) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      1 ≤ |orientation (q i) (q j) (q k)| ∧
        (0 < orientation (q i) (q j) (q k) ↔ 0 < orientation (p i) (p j) (p k)) ∧
        (orientation (q i) (q j) (q k) < 0 ↔ orientation (p i) (p j) (p k) < 0) := by
    let a : TripleIndex m := ⟨(i,j,k),hij,hik,hjk⟩
    simpa only [base, Sum.elim_inr, a, eval_determinantPoly, hy, q] using hq (.inr a)
  refine ⟨q,fun i j => hR (.inl (i,j)), ?_, fun i j k hij hik hjk => (ht' i j k hij hik hjk).1,
    fun i j k hij hik hjk => (ht' i j k hij hik hjk).2⟩
  intro i j hij
  let a : PairIndex m := ⟨(i,j),hij⟩
  exact ⟨d a, by simpa only [base, Sum.elim_inl, a, eval_coordDiff, q] using (hq (.inl a)).1⟩

end IntegerDrawing
