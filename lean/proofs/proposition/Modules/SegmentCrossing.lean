import DrawingGeometry

namespace IntegerDrawing

theorem orientation_cycle (p q r : Pt45) :
    orientation p q r = orientation q r p := by unfold orientation; ring

theorem orientation_relation (p q r s : Pt45) :
    orientation p q s - orientation p q r = orientation r s p - orientation r s q := by
  unfold orientation
  ring

/-- If each segment crosses the line through the other segment, their
    interpolated points agree. -/
theorem intersect_of_opposite_sides {p q r s : Pt45}
    (h₁ : orientation p q r * orientation p q s < 0)
    (h₂ : orientation r s p * orientation r s q < 0) :
    (segment ℝ p q ∩ segment ℝ r s).Nonempty := by
  let a := orientation p q r
  let b := orientation p q s
  let c := orientation r s p
  let d := orientation r s q
  have he : b - a = c - d := orientation_relation p q r s
  change a * b < 0 at h₁
  change c * d < 0 at h₂
  have hz : b - a ≠ 0 := by
    rcases mul_neg_iff.mp h₁ with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> linarith
  have weights {x y : ℝ} (h : x * y < 0) : 0 ≤ y / (y-x) ∧ 0 ≤ -x / (y-x) := by
    rcases mul_neg_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨div_nonneg_iff.mpr (Or.inr ⟨hy.le, sub_nonpos.mpr (hy.le.trans hx.le)⟩),
        div_nonneg_iff.mpr (Or.inr ⟨neg_nonpos.mpr hx.le, sub_nonpos.mpr (hy.le.trans hx.le)⟩)⟩
    · exact ⟨div_nonneg hy.le (by linarith), div_nonneg (by linarith) (by linarith)⟩
  have hw₁ := weights h₁
  have hw₂ := weights (mul_comm c d ▸ h₂ : d*c<0)
  rw [← he] at hw₂
  have hab : b / (b-a) + -a / (b-a) = 1 := by rw [← add_div]; field_simp; ring
  have hcd : c / (b-a) + -d / (b-a) = 1 := by
    rw [← add_div, he]
    have hz' : c-d ≠ 0 := he ▸ hz
    field_simp
    ring
  let x := (c / (b-a)) • q + (-d / (b-a)) • p
  refine ⟨x, ⟨-d/(b-a), c/(b-a), hw₂.2, hw₂.1, (by rwa [add_comm]), by dsimp [x]; abel⟩,
    ⟨b/(b-a), -a/(b-a), hw₁.1, hw₁.2, hab, ?_⟩⟩
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i
  change b / (b-a) * r i + (-a / (b-a)) * s i =
    c / (b-a) * q i + (-d / (b-a)) * p i
  field_simp
  fin_cases i <;> dsimp [a,b,c,d,orientation] <;> ring

theorem same_side_of_disjoint {p q r s : Pt45}
    (hpqr : orientation p q r ≠ 0) (hpqs : orientation p q s ≠ 0)
    (hrsp : orientation r s p ≠ 0) (hrsq : orientation r s q ≠ 0)
    (h : IsEmpty ↑(segment ℝ p q ∩ segment ℝ r s)) :
    0 < orientation p q r * orientation p q s ∨
      0 < orientation r s p * orientation r s q := by
  by_contra! hn
  have h₁ := lt_of_le_of_ne hn.1 (mul_ne_zero hpqr hpqs)
  have h₂ := lt_of_le_of_ne hn.2 (mul_ne_zero hrsp hrsq)
  obtain ⟨x,hx⟩ := intersect_of_opposite_sides h₁ h₂
  exact h.false ⟨x,hx⟩

theorem strict_in_general_position {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (hp : Strict45 G p)
    (hgen : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orientation (p i) (p j) (p k) ≠ 0) :
    ∀ i j k l, G.Adj i j → G.Adj k l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      0 < orientation (p i) (p j) (p k) * orientation (p i) (p j) (p l) ∨
      0 < orientation (p k) (p l) (p i) * orientation (p k) (p l) (p j) := by
  intro i j k l hi hk hik hil hjk hjl
  have hn : s(i,j) ≠ s(k,l) := fun he =>
    (Sym2.eq_iff.mp he).elim (fun h => hik h.1) (fun h => hil h.1)
  refine same_side_of_disjoint (hgen i j k hi.ne hik hjk) (hgen i j l hi.ne hil hjl)
    (hgen k l i hk.ne hik.symm hil.symm) (hgen k l j hk.ne hjk.symm hjl.symm) ?_
  constructor
  rintro ⟨x,hx⟩
  obtain ⟨w,⟨hw₁,hw₂⟩,_⟩ := hp.1.2 i j k l hi hk hn hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
  rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
  · exact hik h
  · exact hil h
  · exact hjk h
  · exact hjl h

end IntegerDrawing
