import DrawingGeometry

namespace IntegerDrawing

noncomputable def matrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix45 n :=
  fun i j => @decide (G.Adj i j) (Classical.propDecidable _)

theorem matrix_true {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} :
    matrix G i j = true ↔ G.Adj i j := by simp [matrix]

theorem oriented_drawing {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (hinj : Function.Injective p)
    (hgen : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orientation (p i) (p j) (p k) ≠ 0)
    (hsep : ∀ i j k l, i < j → k < l → G.Adj i j → G.Adj k l →
      i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      0 < orientation (p i) (p j) (p k) * orientation (p i) (p j) (p l) ∨
      0 < orientation (p k) (p l) (p i) * orientation (p k) (p l) (p j)) :
    Strict45 G p := by
  refine ⟨⟨hinj, ?_⟩, ?_⟩
  · suffices hordered : ∀ i j k l, i < j → k < l → G.Adj i j → G.Adj k l →
        s(i,j) ≠ s(k,l) → segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l) ⊆
          p '' (({i,j} : Set (Fin n)) ∩ {k,l}) by
      intro i j k l hij hkl hne
      rcases hij.ne.lt_or_gt with h₁ | h₁ <;> rcases hkl.ne.lt_or_gt with h₂ | h₂
      · exact hordered i j k l h₁ h₂ hij hkl hne
      · rw [segment_symm ℝ (p k) (p l), Set.pair_comm k l]
        apply hordered i j l k h₁ h₂ hij hkl.symm
        simpa only [← Sym2.eq_swap (a := k) (b := l)] using hne
      · rw [segment_symm ℝ (p i) (p j), Set.pair_comm i j]
        apply hordered j i k l h₁ h₂ hij.symm hkl
        simpa only [← Sym2.eq_swap (a := i) (b := j)] using hne
      · rw [segment_symm ℝ (p i) (p j), segment_symm ℝ (p k) (p l),
          Set.pair_comm i j, Set.pair_comm k l]
        apply hordered j i l k h₁ h₂ hij.symm hkl.symm
        simpa only [← Sym2.eq_swap (a := i) (b := j),
          ← Sym2.eq_swap (a := k) (b := l)] using hne
    intro i j k l hij hkl hadj hadj' hne z hz
    have endpoint {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
        (h₁ : z ∈ segment ℝ (p a) (p b)) (h₂ : z ∈ segment ℝ (p a) (p c)) :
        z = p a := only_shared_endpoint (hgen a b c hab hac hbc) h₁ h₂
    by_cases hik : i = k
    · subst k
      have hjl : j ≠ l := fun h => hne (h ▸ rfl)
      exact ⟨i, ⟨by simp, by simp⟩, (endpoint hij.ne hkl.ne hjl hz.1 hz.2).symm⟩
    by_cases hil : i = l
    · subst l
      have hjk : j ≠ k := fun h => hne (Sym2.eq_iff.mpr (Or.inr ⟨rfl,h⟩))
      exact ⟨i, ⟨by simp, by simp⟩,
        (endpoint hij.ne hkl.ne.symm hjk hz.1 ((segment_symm ℝ (p k) (p i)) ▸ hz.2)).symm⟩
    by_cases hjk : j = k
    · subst k
      exact ⟨j, ⟨by simp, by simp⟩,
        (endpoint hij.ne.symm hkl.ne hil ((segment_symm ℝ (p i) (p j)) ▸ hz.1) hz.2).symm⟩
    by_cases hjl : j = l
    · subst l
      exact ⟨j, ⟨by simp, by simp⟩, (endpoint hij.ne.symm hkl.ne.symm hik
        ((segment_symm ℝ (p i) (p j)) ▸ hz.1) ((segment_symm ℝ (p k) (p j)) ▸ hz.2)).symm⟩
    rcases hsep i j k l hij hkl hadj hadj' hik hil hjk hjl with h | h
    · exact False.elim ((separate_of_same_side h hz.2) (orientation_vanishes hz.1))
    · exact False.elim ((separate_of_same_side h hz.1) (orientation_vanishes hz.2))
  · intro i j hij k hk
    by_contra! h
    exact hgen i j k hij.ne h.1.symm h.2.symm (orientation_vanishes hk)

theorem strict_of_score {n b : ℕ} {G : SimpleGraph (Fin n)} {p : Map45 n b}
    (h : score45 (matrix G) p = 1) : Strict45 G (position ∘ p) := by
  obtain ⟨hp₁,hp₂,hp₃⟩ := score_one_iff.mp h
  apply oriented_drawing (position_injective.comp (fun _ _ h => by by_contra hn; exact hp₁ _ _ hn h))
  · intro i j k hij hik hjk
    simpa only [Function.comp_apply, orientation_cast, Int.cast_ne_zero] using hp₂ i j k hij hik hjk
  · intro i j k l hij hkl hi hk hik hil hjk hjl
    simp only [Function.comp_apply, orientation_cast, ← Int.cast_mul, Int.cast_pos]
    exact hp₃ i j k l hij hkl (matrix_true.mpr hi) (matrix_true.mpr hk) hik hil hjk hjl

theorem attained_of_grid_realization (n : ℕ)
    (hgrid : ∀ G : SimpleGraph (Fin n), planar45 G →
      ∃ p : Map45 n (side45 n), score45 (matrix G) p = 1) :
    ∃ P : Finset Pt45, P.card = exact45 n ∧ universal45 n P := by
  classical
  obtain ⟨batch, hb, hcard, _⟩ := exact_eq_minimum_score n
  let used := (Finset.univ : Finset (Matrix45 n × Fin n)).image (fun a => batch a.1 a.2)
  let P := used.map ⟨position, position_injective⟩
  refine ⟨P, ?_, fun G hG => ?_⟩
  · simpa only [P, Finset.card_map, used, used45] using hcard
  · refine ⟨position ∘ batch (matrix G), strict_of_score (hb _ (hgrid G hG)), fun i => ?_⟩
    exact Finset.mem_map.mpr ⟨_, Finset.mem_image.mpr ⟨(matrix G,i), Finset.mem_univ _, rfl⟩, rfl⟩

end IntegerDrawing
