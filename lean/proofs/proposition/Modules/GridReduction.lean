import GridValidity

namespace IntegerDrawing

def readAdj {n : ℕ} (a : Matrix45 n) (i j : Fin n) : Prop :=
  i ≠ j ∧ a (min i j) (max i j) = true

def graph {n : ℕ} (a : Matrix45 n) : SimpleGraph (Fin n) where
  Adj := readAdj a
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem ordered_graph {n : ℕ} (a : Matrix45 n) {i j : Fin n} (h : i < j) :
    (graph a).Adj i j ↔ a i j = true := by
  change readAdj a i j ↔ _
  simp [readAdj, min_eq_left h.le, max_eq_right h.le, h.ne]

theorem matrix_graph_score {n b : ℕ} (a : Matrix45 n) (p : Map45 n b) :
    score45 (matrix (graph a)) p = 1 ↔ score45 a p = 1 := by
  rw [score_one_iff, score_one_iff]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> refine ⟨h₁,h₂,?_⟩
  · intro i j k l hij hkl hi hk
    exact h₃ i j k l hij hkl (matrix_true.mpr ((ordered_graph a hij).mpr hi))
      (matrix_true.mpr ((ordered_graph a hkl).mpr hk))
  · intro i j k l hij hkl hi hk
    exact h₃ i j k l hij hkl ((ordered_graph a hij).mp (matrix_true.mp hi))
      ((ordered_graph a hkl).mp (matrix_true.mp hk))

theorem graph_planar_of_score {n b : ℕ} {a : Matrix45 n}
    (h : ∃ q : Map45 n b, score45 a q = 1) : planar45 (graph a) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨position ∘ q, strict_of_score ((matrix_graph_score a q).mpr hq)⟩

theorem cost_of_grid {n b : ℕ} (hb : 0 < b) {U : Finset (Cell45 b)}
    (hU : ∀ a : Matrix45 n, planar45 (graph a) →
      ∃ q : Map45 n b, score45 a q = 1 ∧ ∀ i, q i ∈ U) :
    ∃ x : Batch45 n b, Admissible x ∧ used45 x ≤ U.card := by
  classical
  cases n with
  | zero =>
    let x : Batch45 0 b := fun _ i => Fin.elim0 i
    refine ⟨x, ?_, by simp [used45]⟩
    intro a ha
    unfold score45
    rfl
  | succ n =>
    let p₀ : Cell45 b := (⟨0,hb⟩,⟨0,hb⟩)
    let M := (⊥ : SimpleGraph (Fin (n + 1)))
    let a₀ := fun _ _ : Fin (n + 1) => false
    have h₀ : graph a₀ = M := by ext i j; simp [graph, readAdj, M, a₀]
    have hp : planar45 M := by
      let v (i : Fin (n + 1)) : Pt45 := WithLp.toLp 2 ![(i.val : ℝ), 0]
      have hinj : Function.Injective v := by
        intro i j hi
        have h : (i.val : ℝ) = j.val := congrArg (fun y : Pt45 => y 0) hi
        exact Fin.ext (by exact_mod_cast h)
      exact ⟨v, ⟨⟨hinj, by simp [M]⟩, by simp [M]⟩⟩
    have hUn : U.Nonempty := by
      obtain ⟨q, _, hq⟩ := hU a₀ (h₀.symm ▸ hp)
      exact ⟨q 0, hq 0⟩
    let x : Batch45 (n+1) b := fun a =>
      if h : planar45 (graph a) then (hU a h).choose else fun _ => hUn.choose
    refine ⟨x, ?_, ?_⟩
    · intro a h
      have hp := graph_planar_of_score h
      simpa [x, dite_eq_left hp] using (hU a hp).choose_spec.1
    · apply Finset.card_le_card
      intro z hz
      obtain ⟨⟨a,i⟩, _, rfl⟩ := Finset.mem_image.mp hz
      by_cases h : planar45 (graph a)
      · simpa [x, dite_eq_left h] using (hU a h).choose_spec.2 i
      · simpa [x, dite_eq_right h] using hUn.choose_spec

theorem lower_of_simultaneous_realization {n : ℕ} {Q : Finset Pt45}
    (hgrid : ∃ U : Finset (Cell45 (side45 n)), U.card ≤ Q.card ∧
      ∀ a : Matrix45 n, planar45 (graph a) →
        ∃ q : Map45 n (side45 n), score45 a q = 1 ∧ ∀ i, q i ∈ U) :
    exact45 n ≤ Q.card := by
  obtain ⟨U,hc,hu⟩ := hgrid
  obtain ⟨x,hx,hu'⟩ := cost_of_grid (side_pos n) hu
  obtain ⟨_,_,_,hm⟩ := exact_eq_minimum_score n
  exact (hm x hx).trans (hu'.trans hc)

end IntegerDrawing
