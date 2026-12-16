import Simultaneous

namespace IntegerDrawing

theorem determinant_error {p q r p' q' r' : Pt45} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (he' : e ≤ 1)
    (hp : ∀ j, |p j| ≤ R) (hq : ∀ j, |q j| ≤ R) (hr : ∀ j, |r j| ≤ R)
    (hp' : ∀ j, |p' j-p j| ≤ e) (hq' : ∀ j, |q' j-q j| ≤ e)
    (hr' : ∀ j, |r' j-r j| ≤ e) :
    |orientation p' q' r' - orientation p q r| ≤ 16 * (R+1) * e := by
  have hm (a b a' b' : ℝ)
      (ha : |a| ≤ 2*R) (hb : |b| ≤ 2*R)
      (ha' : |a'-a| ≤ 2*e) (hb' : |b'-b| ≤ 2*e) :
      |a'*b' - a*b| ≤ 8*(R+1)*e := by
    have ha'' : |a'| ≤ 2*(R+1) := calc
      |a'| = |(a'-a)+a| := by rw [sub_add_cancel]
      _ ≤ |a'-a| + |a| := abs_add_le _ _
      _ ≤ 2*(R+1) := by linarith
    rw [show a'*b' - a*b = a'*(b'-b) + (a'-a)*b by ring]
    calc
      _ ≤ |a'*(b'-b)| + |(a'-a)*b| := abs_add_le _ _
      _ ≤ 2*(R+1)*(2*e) + (2*e)*(2*R) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul ha'' hb' (abs_nonneg _) (by positivity))
          (mul_le_mul ha' hb (abs_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith
  have hb {a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) : |a-b| ≤ 2*R := calc
    _ ≤ |a| + |b| := abs_sub _ _
    _ ≤ _ := by linarith
  have hd {a b a' b' : ℝ} (ha : |a'-a| ≤ e) (hb : |b'-b| ≤ e) :
      |(a'-b')-(a-b)| ≤ 2*e := by
    rw [show (a'-b')-(a-b) = (a'-a)-(b'-b) by ring]
    exact (abs_sub _ _).trans (by linarith)
  unfold orientation
  rw [show (q' 0-p' 0)*(r' 1-p' 1)-(q' 1-p' 1)*(r' 0-p' 0) -
      ((q 0-p 0)*(r 1-p 1)-(q 1-p 1)*(r 0-p 0)) =
      ((q' 0-p' 0)*(r' 1-p' 1)-(q 0-p 0)*(r 1-p 1)) -
        ((q' 1-p' 1)*(r' 0-p' 0)-(q 1-p 1)*(r 0-p 0)) by ring]
  apply (abs_sub _ _).trans
  have h₁ := hm _ _ _ _ (hb (hq 0) (hp 0)) (hb (hr 1) (hp 1))
    (hd (hq' 0) (hp' 0)) (hd (hr' 1) (hp' 1))
  have h₂ := hm _ _ _ _ (hb (hq 1) (hp 1)) (hb (hr 0) (hp 0))
    (hd (hq' 1) (hp' 1)) (hd (hr' 0) (hp' 0))
  linarith

theorem orientation_translate_scale (a b c t : Pt45) (s : ℝ) :
    orientation (s • a + t) (s • b + t) (s • c + t) = s^2 * orientation a b c := by
  simp only [orientation, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

def roundingSide (R : ℕ) : ℕ := 1024 * (R+1)^2

theorem keeps_sign_after_rounding {m : ℕ} (p : Fin m → Pt45) (R : ℕ)
    (hb : ∀ i j, |p i j| ≤ (R : ℝ))
    (hsep : ∀ i j, i ≠ j → ∃ k : Fin 2, 1 ≤ |p i k-p j k|)
    (hdet : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      1 ≤ |orientation (p i) (p j) (p k)|) :
    ∃ q : Fin m → Cell45 (roundingSide R), Function.Injective q ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        (0 < det45 (q i) (q j) (q k) ↔ 0 < orientation (p i) (p j) (p k)) ∧
        (det45 (q i) (q j) (q k) < 0 ↔ orientation (p i) (p j) (p k) < 0) := by
  let t : ℝ := 128 * ((R : ℝ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  let shift : Pt45 := WithLp.toLp 2 ![(R : ℝ),(R : ℝ)]
  let z (i : Fin m) (j : Fin 2) : ℝ := t * (p i j + (R : ℝ))
  have hz (i j) : 0 ≤ z i j := by
    have h := (abs_le.mp (hb i j)).1
    exact mul_nonneg ht.le (by linarith)
  have hz' (i j) : z i j < (roundingSide R : ℝ) := by
    have hr : (0 : ℝ) ≤ R := by positivity
    have h := (abs_le.mp (hb i j)).2
    have hp := mul_le_mul_of_nonneg_left (show p i j + R ≤ 2 * R by linarith) ht.le
    change z i j ≤ t * (2 * R) at hp
    have hbound : t * (2 * R) < (roundingSide R : ℝ) := by
      simp only [t, roundingSide, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat]
      nlinarith only [hr, sq_nonneg (R : ℝ)]
    exact hp.trans_lt hbound
  let q (i : Fin m) : Cell45 (roundingSide R) :=
    (⟨⌊z i 0⌋₊, by exact_mod_cast (Nat.floor_le (hz i 0)).trans_lt (hz' i 0)⟩,
      ⟨⌊z i 1⌋₊, by exact_mod_cast (Nat.floor_le (hz i 1)).trans_lt (hz' i 1)⟩)
  let v (i : Fin m) : Pt45 := (1/t) • position (q i) - shift
  have hshift (j : Fin 2) : shift j = R := by fin_cases j <;> rfl
  have hpos (i j) : position (q i) j = (⌊z i j⌋₊ : ℝ) := by fin_cases j <;> rfl
  have herr (i j) : |v i j - p i j| ≤ 1/t := by
    change |(1/t) * position (q i) j - shift j - p i j| ≤ 1/t
    rw [hshift, hpos, abs_le]
    obtain h1 := Nat.floor_le (hz i j)
    obtain h2 := Nat.lt_floor_add_one (z i j)
    have he : 1 / t * (⌊z i j⌋₊ : ℝ) - (R : ℝ) - p i j =
        ((⌊z i j⌋₊ : ℝ) - z i j) / t := by
      dsimp [z]
      field_simp
      <;> ring
    rw [he, ← neg_div]
    exact ⟨(div_le_div_iff_of_pos_right ht).mpr (by linarith),
      (div_le_div_iff_of_pos_right ht).mpr (by linarith)⟩
  have hst : 1 / t ≤ 1 := (div_le_iff₀ ht).mpr (by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) R])
  refine ⟨q, ?_, ?_⟩
  · intro i j he
    by_contra hne
    obtain ⟨k, hk⟩ := hsep i j hne
    have he' : v i = v j := by simp [v, he]
    have h := abs_sub (v i k-p j k) (v i k-p i k)
    rw [show v i k - p j k - (v i k-p i k) = p i k-p j k by ring, he'] at h
    have h₁ := herr j k
    have h₂ := herr i k
    rw [he'] at h₂
    have hsmall : (2 : ℝ)/t < 1 := (div_lt_iff₀ ht).mpr
      (by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) R])
    have htwo : 1/t+1/t = 2/t := by rw [← add_div]; norm_num
    exact (not_lt_of_ge (hk.trans (h.trans ((add_le_add h₁ h₂).trans_eq htwo)))) hsmall
  · intro i j k hij hik hjk
    have H := determinant_error (Nat.cast_nonneg (α := ℝ) R)
      (div_nonneg (by norm_num) ht.le) hst (hb i) (hb j) (hb k)
      (herr i) (herr j) (herr k)
    have he : (16 : ℝ) * ((R : ℝ)+1) * (1/t) = 1/8 := by
      dsimp [t]
      field_simp
      <;> ring
    rw [he, abs_le] at H
    have h := abs_cases (orientation (p i) (p j) (p k))
    have hdet' := hdet i j k hij hik hjk
    have hscale : orientation (v i) (v j) (v k) =
      (1/t)^2 * (det45 (q i) (q j) (q k) : ℝ) := by
      simpa only [v, sub_eq_add_neg, orientation_cast] using
        orientation_translate_scale (position (q i)) (position (q j)) (position (q k))
          (-shift) (1/t)
    have hs : 0 < (1/t)^2 := by positivity
    have hpos' : 0 < orientation (v i) (v j) (v k) ↔ 0 < (det45 (q i) (q j) (q k) : ℝ) := by
      rw [hscale, mul_pos_iff_of_pos_left hs]
    have hneg' : orientation (v i) (v j) (v k) < 0 ↔ (det45 (q i) (q j) (q k) : ℝ) < 0 := by
      rw [hscale]
      exact ⟨fun h => (mul_neg_iff.mp h).elim (fun h => h.2)
        (fun h => False.elim ((not_lt_of_ge hs.le) h.1)), mul_neg_of_pos_of_neg hs⟩
    constructor
    · rw [← Int.cast_pos (R := ℝ), ← hpos']
      rcases h with h | h <;> rw [h.1] at hdet' <;> constructor <;> intro hh <;> linarith
    · rw [← Int.cast_lt_zero (R := ℝ), ← hneg']
      rcases h with h | h <;> rw [h.1] at hdet' <;> constructor <;> intro hh <;> linarith

end IntegerDrawing
