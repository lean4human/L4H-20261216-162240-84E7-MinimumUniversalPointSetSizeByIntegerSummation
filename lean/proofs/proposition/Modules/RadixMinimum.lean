import Target
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace IntegerDrawing
open Finset

theorem score_cases {n b : ℕ} (a : Matrix45 n) (p : Map45 n b) :
    score45 a p = 0 ∨ score45 a p = 1 := by
  unfold score45
  dsimp only
  split <;> simp

theorem weight_cases {n b : ℕ} (a : Matrix45 n) (p : Map45 n b) :
    weight45 a p = 0 ∨ weight45 a p = 1 := by
  classical
  by_cases h : ∃ q : Map45 n b, score45 a q = 1
  · obtain ⟨q, hq⟩ := h
    have hz : (∏ q' : Map45 n b, (1 - score45 a q')) = 0 := by
      exact prod_eq_zero (mem_univ q) (by simp [hq])
    simpa [weight45, hz] using score_cases a p
  · have hz (q) : score45 a q = 0 := (score_cases a q).resolve_right (fun hq => h ⟨q,hq⟩)
    right
    simp [weight45, hz]

theorem weight_one {n b : ℕ} (a : Matrix45 n) (p : Map45 n b) :
    weight45 a p = 1 ↔ (∃ q : Map45 n b, score45 a q = 1) → score45 a p = 1 := by
  classical
  by_cases h : ∃ q : Map45 n b, score45 a q = 1
  · obtain ⟨q, hq⟩ := h
    have hz : (∏ q' : Map45 n b, (1 - score45 a q')) = 0 :=
      prod_eq_zero (mem_univ q) (by simp [hq])
    simp [weight45, hz, show ∃ q : Map45 n b, score45 a q = 1 from ⟨q,hq⟩]
  · have hz (q) : score45 a q = 0 := (score_cases a q).resolve_right (fun hq => h ⟨q,hq⟩)
    simp [weight45, hz]

def Admissible {n b : ℕ} (x : Batch45 n b) : Prop :=
  ∀ a, (∃ q : Map45 n b, score45 a q = 1) → score45 a (x a) = 1

theorem exists_admissible {n b : ℕ} (hb : 0 < b) :
    ∃ x : Batch45 n b, Admissible x := by
  classical
  let p : Map45 n b := fun _ => (⟨0,hb⟩,⟨0,hb⟩)
  let x : Batch45 n b := fun a =>
    if h : ∃ q : Map45 n b, score45 a q = 1 then h.choose else p
  exact ⟨x, fun a h => by simpa [x, dite_eq_left h] using h.choose_spec⟩

theorem matrix_card (n : ℕ) : Fintype.card (Matrix45 n) = 2 ^ (n*n) := by
  simp [Matrix45, pow_mul]

theorem batch_card (n b : ℕ) : Fintype.card (Batch45 n b) = (b*b)^(slots45 n) := by
  simp [Batch45, Map45, Cell45, slots45, Fintype.card_prod,
    pow_mul]

theorem used_le_slots {n b : ℕ} (x : Batch45 n b) : used45 x ≤ slots45 n := by
  unfold used45
  exact card_image_le.trans (by simp [slots45, Fintype.card_prod, pow_mul, mul_comm])

theorem sum_term {n b : ℕ} (x : Batch45 n b) :
    (∏ a : Matrix45 n, weight45 a (x a)) =
      @ite ℕ (Admissible x) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases h : Admissible x
  · simp [h, fun a => (weight_one a (x a)).mpr (h a)]
  · have h' : ¬ ∀ a, weight45 a (x a) = 1 := by
      simpa only [weight_one, Admissible] using h
    push Not at h'
    obtain ⟨a, ha⟩ := h'
    have hz := (weight_cases a (x a)).resolve_right ha
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ a) hz

theorem log_total (n b : ℕ) (hb : 0 < b) :
    ∃ x : Batch45 n b, Admissible x ∧
      Nat.log (radix45 n b) (total45 n b) = slots45 n - used45 x ∧
      ∀ y : Batch45 n b, Admissible y → used45 x ≤ used45 y := by
  classical
  let allowed := (univ : Finset (Batch45 n b)).filter Admissible
  obtain ⟨z,hz⟩ := exists_admissible (n:=n) hb
  have hne : allowed.Nonempty := ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_image allowed used45 hne
  have hax := (mem_filter.mp hx).2
  have h (y : Batch45 n b) (hay : Admissible y) : used45 x ≤ used45 y :=
    hmin y (mem_filter.mpr ⟨mem_univ _, hay⟩)
  refine ⟨x, hax, ?_, h⟩
  let B := radix45 n b
  let e := slots45 n - used45 x
  let term (y : Batch45 n b) :=
    (∏ a : Matrix45 n, weight45 a (y a)) * B ^ (slots45 n - used45 y)
  change Nat.log B (∑ y, term y) = e
  have hB : 0 < B := by simp [B, radix45]
  have hxe : term x = B ^ e := by simp [term, sum_term, hax, e]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [← hxe]
    exact single_le_sum (f := term) (fun _ _ => Nat.zero_le _) (mem_univ x)
  · calc
      (∑ y, term y) ≤ ∑ _ : Batch45 n b, B ^ e := by
        apply sum_le_sum
        intro y _
        by_cases hy : Admissible y
        · simp only [term, sum_term, ite_eq_left hy, one_mul]
          exact pow_le_pow_right₀ (Nat.succ_le_of_lt hB) (Nat.sub_le_sub_left (h y hy) _)
        · simp [term, sum_term, hy]
      _ = (B - 1) * B ^ e := by
        rw [sum_const, nsmul_eq_mul, card_univ, batch_card]
        simp [B, radix45]
      _ < B ^ (e+1) := by
        rw [pow_succ, mul_comm (B ^ e)]
        exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hB (by decide)) (pow_pos hB _)

theorem side_pos (n : ℕ) : 0 < side45 n := by
  unfold side45
  split <;> positivity

theorem exact_eq_minimum_score (n : ℕ) :
    ∃ x : Batch45 n (side45 n), Admissible x ∧ used45 x = exact45 n ∧
      ∀ y : Batch45 n (side45 n), Admissible y → exact45 n ≤ used45 y := by
  obtain ⟨x,hx,he,hm⟩ := log_total n _ (side_pos n)
  have he' : exact45 n = used45 x := by
    rw [exact45, he]
    have hu := used_le_slots x
    omega
  exact ⟨x,hx,he'.symm,fun y hy => he'.symm ▸ hm y hy⟩

end IntegerDrawing
