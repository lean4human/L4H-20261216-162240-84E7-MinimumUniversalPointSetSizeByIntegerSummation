import RadixMinimum

namespace IntegerDrawing

def position {b : ℕ} (p : Cell45 b) : Pt45 :=
  WithLp.toLp 2 ![(p.1.val : ℝ), (p.2.val : ℝ)]

theorem position_injective {b : ℕ} : Function.Injective (@position b) := by
  intro p q h
  have h₀ : (p.1.val : ℝ) = q.1.val := congrArg (fun x : Pt45 => x 0) h
  have h₁ : (p.2.val : ℝ) = q.2.val := congrArg (fun x : Pt45 => x 1) h
  exact Prod.ext (Fin.ext (by exact_mod_cast h₀)) (Fin.ext (by exact_mod_cast h₁))

def orientation (p q r : Pt45) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

theorem orientation_flip (p q r : Pt45) :
    orientation q p r = -orientation p q r := by unfold orientation; ring

theorem orientation_segment {p q a b x : Pt45} {s t : ℝ} (hst : s+t=1)
    (h : s • a + t • b = x) :
    orientation p q x = s * orientation p q a + t * orientation p q b := by
  have h₀ : s * a 0 + t * b 0 = x 0 := congrArg (fun y : Pt45 => y 0) h
  have h₁ : s * a 1 + t * b 1 = x 1 := congrArg (fun y : Pt45 => y 1) h
  unfold orientation
  rw [← h₀, ← h₁]
  linear_combination (p 0 * (q 1 - p 1) - p 1 * (q 0 - p 0)) * (-hst)

theorem orientation_vanishes {p q x : Pt45} (hx : x ∈ segment ℝ p q) :
    orientation p q x = 0 := by
  obtain ⟨s,t,hs,ht,hst,hx⟩ := hx
  rw [orientation_segment hst hx]
  simp [orientation, mul_comm]

theorem orientation_cast {b : ℕ} (p q r : Cell45 b) :
    orientation (position p) (position q) (position r) = (det45 p q r : ℝ) := by
  unfold orientation det45 position
  push_cast
  rfl

theorem separate_of_same_side {p q a b x : Pt45}
    (h : 0 < orientation p q a * orientation p q b)
    (hx : x ∈ segment ℝ a b) : orientation p q x ≠ 0 := by
  obtain ⟨s,t,hs,ht,hst,hx⟩ := hx
  rw [orientation_segment hst hx]
  have hpos : 0 < s ∨ 0 < t := by
    rcases lt_or_eq_of_le hs with hn | hn
    · exact Or.inl hn
    · right
      linarith only [hn, hst]
  rcases mul_pos_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · apply ne_of_gt
    rcases hpos with h' | h'
    · exact add_pos_of_pos_of_nonneg (mul_pos h' h₁) (mul_nonneg ht h₂.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs h₁.le) (mul_pos h' h₂)
  · apply ne_of_lt
    rcases hpos with h' | h'
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h' h₁)
        (mul_nonpos_of_nonneg_of_nonpos ht h₂.le)
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hs h₁.le)
        (mul_neg_of_pos_of_neg h' h₂)

theorem only_shared_endpoint {p q r x : Pt45} (h : orientation p q r ≠ 0)
    (hx : x ∈ segment ℝ p q) (hx' : x ∈ segment ℝ p r) : x = p := by
  obtain ⟨s,t,hs,ht,hst,he⟩ := hx'
  have hz := orientation_vanishes hx
  rw [orientation_segment hst he, show orientation p q p = 0 by simp [orientation],
    mul_zero, zero_add, mul_eq_zero] at hz
  have ht' := hz.resolve_right h
  have hs' : s = 1 := by linarith only [ht', hst]
  rw [ht', hs', zero_smul, one_smul, add_zero] at he
  exact he.symm

theorem score_one_iff {n b : ℕ} {a : Matrix45 n} {p : Map45 n b} :
    score45 a p = 1 ↔
     (∀ i j, i ≠ j → p i ≠ p j) ∧
     (∀ i j k, i ≠ j → i ≠ k → j ≠ k → det45 (p i) (p j) (p k) ≠ 0) ∧
     (∀ i j k l : Fin n, i < j → k < l → a i j = true → a k l = true →
       i ≠ k → i ≠ l → j ≠ k → j ≠ l →
       0 < det45 (p i) (p j) (p k) * det45 (p i) (p j) (p l) ∨
       0 < det45 (p k) (p l) (p i) * det45 (p k) (p l) (p j)) := by
  unfold score45
  dsimp only
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not,
    List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true_iff, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun i j => (h i j j j).1.1, fun i j k => (h i j k k).1.2,
      fun i j k l => (h i j k l).2⟩
  · rintro ⟨h₁,h₂,h₃⟩ i j k l
    exact ⟨⟨h₁ i j,h₂ i j k⟩,h₃ i j k l⟩

end IntegerDrawing
