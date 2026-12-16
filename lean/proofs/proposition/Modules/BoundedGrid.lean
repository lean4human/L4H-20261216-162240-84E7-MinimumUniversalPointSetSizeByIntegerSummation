import OrientationSystem
import RadiusArithmetic

namespace IntegerDrawing

theorem bounded_orderTypes_of_large {n : ℕ} (hn : ¬ n ≤ 1) : boundedOrderTypes n := by
  intro m hm p hp hg
  obtain ⟨s,hs,hsep,hdet⟩ := scaled_separated hp hg
  let R := 2^(2^((slots45 n+10)^8))
  let K := 2^((slots45 n+10)^3)
  have hK : 1 ≤ K := Nat.one_le_two_pow
  obtain ⟨v,hv,hsep',hdet',hsv⟩ :=
    bounded_margin_realization (fun i => s • p i) hsep hdet K hK (coefficient_budget hm)
  have hb : ∀ i j, |v i j| ≤ (R : ℝ) := by
    intro i j
    refine (hv i j).trans ?_
    have hr := predetermined_radius (slots45 n) (Fintype.card (DrawingVars m))
      (variable_budget hm (variable_count m))
    have hc := (Nat.cast_le (α := ℝ)).mpr hr
    simp only [Nat.cast_add, Nat.cast_one] at hc
    exact hc
  obtain ⟨q,hq,ht⟩ := keeps_sign_after_rounding v R hb hsep' hdet'
  have hside : side45 n = roundingSide R := by
    unfold side45
    rw [ite_eq_right hn]
    rfl
  rw [hside]
  refine ⟨q,hq,fun i j k hij hik hjk => ?_⟩
  obtain ⟨h₁,h₂⟩ := ht i j k hij hik hjk
  obtain ⟨hv₁,hv₂⟩ := hsv i j k hij hik hjk
  have hd := orientation_translate_scale (p i) (p j) (p k) 0 s
  simp only [add_zero] at hd
  have hss : 0 < s^2 := sq_pos_of_pos hs
  rw [hd] at hv₁ hv₂
  simp only [Function.comp_apply, orientation_cast, Int.cast_pos, Int.cast_lt_zero]
  exact ⟨h₁.trans (hv₁.trans (mul_pos_iff_of_pos_left hss)), h₂.trans (hv₂.trans
    ⟨fun h => (mul_neg_iff.mp h).elim (fun hh => hh.2)
      (fun hh => False.elim ((not_lt_of_ge hss.le) hh.1)),
      mul_neg_of_pos_of_neg hss⟩)⟩

end IntegerDrawing
