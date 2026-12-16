import GridRounding

namespace IntegerDrawing

def SameOrientation {m : ℕ} (p q : Fin m → Pt45) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (0 < orientation (p i) (p j) (p k) ↔ 0 < orientation (q i) (q j) (q k)) ∧
    (orientation (p i) (p j) (p k) < 0 ↔ orientation (q i) (q j) (q k) < 0)

theorem product_pos_transfer {a b c d : ℝ}
    (ha : 0 < a ↔ 0 < c) (hb : 0 < b ↔ 0 < d)
    (ha' : a < 0 ↔ c < 0) (hb' : b < 0 ↔ d < 0) :
    0 < a*b ↔ 0 < c*d := by rw [mul_pos_iff, mul_pos_iff, ha, hb, ha', hb']

theorem score_of_orderType {n m b : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → Fin m} {p : Fin m → Pt45} {q : Fin m → Cell45 b}
    (hf : Function.Injective f) (hq : Function.Injective q)
    (hp : Strict45 G (p ∘ f)) (hg : GeneralPosition p)
    (ht : SameOrientation (position ∘ q) p) :
    score45 (matrix G) (q ∘ f) = 1 := by
  have sep {i j : Fin n} (h : i ≠ j) : f i ≠ f j := fun he => h (hf he)
  have gen : GeneralPosition (p ∘ f) := fun i j k hij hik hjk =>
    hg _ _ _ (sep hij) (sep hik) (sep hjk)
  refine score_one_iff.mpr ⟨(fun _ _ hne he => sep hne (hq he)), ?_, ?_⟩
  · intro i j k hij hik hjk hz
    have he := ht (f i) (f j) (f k) (sep hij) (sep hik) (sep hjk)
    have hz' : det45 (q (f i)) (q (f j)) (q (f k)) = 0 := hz
    simp only [Function.comp_apply, orientation_cast, hz', Int.cast_zero] at he
    exact (gen i j k hij hik hjk) (le_antisymm
      (not_lt.mp (fun h => (lt_irrefl 0) (he.1.mpr h)))
      (not_lt.mp (fun h => (lt_irrefl 0) (he.2.mpr h))))
  · intro i j k l hij hkl hi hk hik hil hjk hjl
    have h (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :=
      ht (f i) (f j) (f k) (sep hij) (sep hik) (sep hjk)
    have h₁ := h i j k hij.ne hik hjk
    have h₂ := h i j l hij.ne hil hjl
    have h₃ := h k l i hkl.ne hik.symm hil.symm
    have h₄ := h k l j hkl.ne hjk.symm hjl.symm
    simp only [Function.comp_apply, orientation_cast] at h₁ h₂ h₃ h₄
    simpa only [Function.comp_apply, ← Int.cast_mul, Int.cast_pos] using
      (strict_in_general_position hp gen i j k l (matrix_true.mp hi) (matrix_true.mp hk) hik hil hjk hjl).imp
        (fun h => (product_pos_transfer h₁.1 h₂.1 h₁.2 h₂.2).mpr h)
        (fun h => (product_pos_transfer h₃.1 h₄.1 h₃.2 h₄.2).mpr h)

theorem choose_uniform_margin {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 < f a) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ a, ε ≤ f a := by
  classical
  let R := insert 1 (Finset.univ.image f)
  have hn : R.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := R.min' hn
  have hm : ε ∈ R := Finset.min'_mem _ _
  have hplus : 0 < ε := by
    rcases Finset.mem_insert.mp hm with he | he
    · simp [he]
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp he
      exact ha ▸ hf a
  exact ⟨ε,hplus,Finset.min'_le _ _ (Finset.mem_insert_self _ _),
    fun a => Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩))⟩

theorem scaled_separated {m : ℕ} {p : Fin m → Pt45} (hp : Function.Injective p)
    (hg : GeneralPosition p) :
    ∃ s : ℝ, 0 < s ∧
      (∀ i j, i ≠ j → ∃ k : Fin 2, 1 ≤ |(s • p i) k - (s • p j) k|) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1 ≤ |orientation (s • p i) (s • p j) (s • p k)| := by
  classical
  let pair := {a : Fin m × Fin m // a.1 ≠ a.2}
  let triple := {a : Fin m × Fin m × Fin m // a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2}
  have hd (a : pair) : ∃ k : Fin 2, 0 < |p a.1.1 k - p a.1.2 k| := by
    by_contra! h
    apply a.2
    apply hp
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    funext k
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h k) (abs_nonneg _)))
  let margin : pair ⊕ triple → ℝ :=
    Sum.elim (fun a => |p a.1.1 (hd a).choose - p a.1.2 (hd a).choose|)
      fun a => |orientation (p a.1.1) (p a.1.2.1) (p a.1.2.2)|
  obtain ⟨ε,he,hle,hm⟩ := choose_uniform_margin margin (by
    intro a
    cases a with
    | inl a => exact (hd a).choose_spec
    | inr a => exact abs_pos.mpr (hg _ _ _ a.2.1 a.2.2.1 a.2.2.2))
  refine ⟨ε⁻¹, inv_pos.mpr he, ?_, ?_⟩
  · intro i j hij
    let a : pair := ⟨(i,j),hij⟩
    refine ⟨(hd a).choose, ?_⟩
    have h := hm (Sum.inl a)
    change ε ≤ |p i (hd a).choose - p j (hd a).choose| at h
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_inv, abs_of_pos he]
    rwa [← div_eq_inv_mul, le_div_iff₀ he, one_mul]
  · intro i j k hij hik hjk
    have h := hm (Sum.inr ⟨(i,j,k),hij,hik,hjk⟩)
    change ε ≤ |orientation (p i) (p j) (p k)| at h
    have hsq : ε^2 ≤ ε := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hle)]
    have ht := orientation_translate_scale (p i) (p j) (p k) 0 ε⁻¹
    simp only [add_zero] at ht
    rw [ht, abs_mul, abs_of_nonneg (sq_nonneg _), inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos he),
      one_mul]
    exact hsq.trans h

theorem some_grid_orderType {m : ℕ} (p : Fin m → Pt45) (hp : Function.Injective p)
    (hg : GeneralPosition p) :
    ∃ b : ℕ, ∃ q : Fin m → Cell45 b, Function.Injective q ∧ SameOrientation (position ∘ q) p := by
  classical
  obtain ⟨s,hs,hs₁,hs₂⟩ := scaled_separated hp hg
  let v (i : Fin m) := s • p i
  let vals : Finset ℝ := insert 0 ((Finset.univ : Finset (Fin m × Fin 2)).image
    fun a => |v a.1 a.2|)
  have hne : vals.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨R,hR⟩ := exists_nat_gt (vals.max' hne)
  have hb (i : Fin m) (j : Fin 2) : |v i j| ≤ (R : ℝ) :=
    (Finset.le_max' _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))).trans hR.le
  obtain ⟨q,hq,ht⟩ := keeps_sign_after_rounding v R hb hs₁ hs₂
  refine ⟨roundingSide R,q,hq,fun i j k hij hik hjk => ?_⟩
  obtain ⟨h₁,h₂⟩ := ht i j k hij hik hjk
  have hd := orientation_translate_scale (p i) (p j) (p k) 0 s
  simp only [add_zero] at hd
  change orientation (v i) (v j) (v k) = _ at hd
  rw [hd] at h₁ h₂
  simp only [Function.comp_apply, orientation_cast, Int.cast_pos, Int.cast_lt_zero]
  have hss : 0 < s^2 := sq_pos_of_pos hs
  exact ⟨h₁.trans (mul_pos_iff_of_pos_left hss), h₂.trans
    ⟨fun h => (mul_neg_iff.mp h).elim (fun h => h.2)
      (fun h => False.elim ((not_lt_of_ge hss.le) h.1)),
      mul_neg_of_pos_of_neg hss⟩⟩

end IntegerDrawing
