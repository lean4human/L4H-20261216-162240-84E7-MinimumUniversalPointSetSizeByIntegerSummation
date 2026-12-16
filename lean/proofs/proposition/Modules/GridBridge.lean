import OrderType

namespace IntegerDrawing

theorem side_ge_one (n : ℕ) : 1 ≤ side45 n := Nat.succ_le_of_lt (side_pos n)

theorem slots_ge (n : ℕ) : n ≤ slots45 n := by
  unfold slots45
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem small_side {n : ℕ} (hn : n ≤ 1) : side45 n = 1 := by
  simp [side45, hn]

theorem small_score {n : ℕ} (hn : n ≤ 1) (a : Matrix45 n) :
    ∃ q : Map45 n (side45 n), score45 a q = 1 := by
  let q : Map45 n (side45 n) := fun _ => (⟨0,side_pos n⟩,⟨0,side_pos n⟩)
  have he (i j : Fin n) : i = j := by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  refine ⟨q, score_one_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i j hij
    exact (hij (he i j)).elim
  · intro i j k hij
    exact (hij (he i j)).elim
  · intro i j k l hij
    exact (hij.ne (he i j)).elim

theorem small_exact {n : ℕ} (hn : n ≤ 1) : exact45 n = n := by
  obtain ⟨x, _, h, _⟩ := exact_eq_minimum_score n
  rw [← h]
  unfold used45
  by_cases hn' : n = 0
  · subst n
    simp
  · have hn1 : n = 1 := by omega
    subst n
    have hside : side45 1 = 1 := small_side (by decide)
    have hm : Subsingleton (Cell45 (side45 1)) := by rw [hside]; infer_instance
    let a : Matrix45 1 := fun _ _ => false
    have he : (Finset.univ.image fun u : Matrix45 1 × Fin 1 => x u.1 u.2) =
        {x a 0} := by
      classical
      ext v
      constructor
      · intro _
        exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
      · intro hv
        rw [Finset.mem_singleton.mp hv]
        exact Finset.mem_image.mpr ⟨(a,0),Finset.mem_univ _,rfl⟩
    rw [he, Finset.card_singleton]

theorem edgeless_planar (n : ℕ) : planar45 (⊥ : SimpleGraph (Fin n)) := by
  let p (i : Fin n) : Pt45 := WithLp.toLp 2 ![(i.val : ℝ), 0]
  have he : Function.Injective p := by
    intro i j h
    apply Fin.ext
    have hp : (i.val : ℝ) = j.val := congrArg (fun x : Pt45 => x 0) h
    exact_mod_cast hp
  exact ⟨p, ⟨⟨he, by simp⟩, by simp⟩⟩

theorem universal_card_ge {n : ℕ} {Q : Finset Pt45} (h : universal45 n Q) :
    n ≤ Q.card := by
  obtain ⟨p,hp,hmem⟩ := h ⊥ (edgeless_planar n)
  let p' : Fin n → Q := fun i => ⟨p i,hmem i⟩
  have h' : Function.Injective p' := fun i j h => hp.1.1 (congrArg Subtype.val h)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective p' h'

theorem small_formula {n : ℕ} (hn : n ≤ 1) :
    (∃ P : Finset Pt45, P.card = exact45 n ∧ universal45 n P) ∧
    ∀ Q : Finset Pt45, universal45 n Q → exact45 n ≤ Q.card := by
  refine ⟨attained_of_grid_realization n (fun G _ => small_score hn (matrix G)), ?_⟩
  intro Q hu
  rw [small_exact hn]
  exact universal_card_ge hu

end IntegerDrawing
