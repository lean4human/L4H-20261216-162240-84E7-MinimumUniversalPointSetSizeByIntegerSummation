import GridBridge

namespace IntegerDrawing

def boundedOrderTypes (n : ℕ) : Prop :=
  ∀ m ≤ slots45 n, ∀ p : Fin m → Pt45, Function.Injective p → GeneralPosition p →
    ∃ q : Fin m → Cell45 (side45 n), Function.Injective q ∧ SameOrientation (position ∘ q) p

theorem grid_of_boundedOrderTypes {n : ℕ} (hbound : boundedOrderTypes n)
    (G : SimpleGraph (Fin n)) (hG : planar45 G) :
    ∃ q : Map45 n (side45 n), score45 (matrix G) q = 1 := by
  obtain ⟨p,hp⟩ := hG
  let f (_ : Unit) := (id : Fin n → Fin n)
  obtain ⟨p',hp',hg,hG'⟩ := generic_simultaneous (fun _ : Unit => G) f
    (fun _ => Function.injective_id) p hp.1.1 (fun _ => hp)
  obtain ⟨q,hq,ht⟩ := hbound n (slots_ge n) p' hp' hg
  exact ⟨q, score_of_orderType Function.injective_id hq (hG' ()) hg ht⟩

theorem selected_points_card {n : ℕ} (Q : Finset Pt45) (hQ : universal45 n Q) :
    ∃ U : Finset Pt45, U ⊆ Q ∧ U.card ≤ slots45 n ∧ universal45 n U := by
  classical
  let A := {a : Matrix45 n // planar45 (graph a)}
  let p (a : A) := (hQ (graph a.1) a.2).choose
  have hp (a : A) : Strict45 (graph a.1) (p a) ∧ ∀ i, p a i ∈ Q :=
    (hQ (graph a.1) a.2).choose_spec
  let U := (Finset.univ : Finset (A × Fin n)).image fun x => p x.1 x.2
  have hsub : U ⊆ Q := by
    intro y hy
    obtain ⟨⟨a,i⟩, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hp a).2 i
  have hcard : U.card ≤ slots45 n := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, slots45, mul_comm n]
    exact Nat.mul_le_mul_right _ (matrix_card n ▸ Fintype.card_le_of_injective
      (fun a : A => a.val) Subtype.val_injective)
  have hag (G : SimpleGraph (Fin n)) : graph (matrix G) = G := by
    ext i j
    change readAdj (matrix G) i j ↔ G.Adj i j
    rcases lt_trichotomy i j with h | h | h
    · simp [readAdj, min_eq_left h.le, max_eq_right h.le, h.ne, matrix_true]
    · subst j
      simp [readAdj]
    · simp [readAdj, min_eq_right h.le, max_eq_left h.le, h.ne.symm, matrix_true,
        SimpleGraph.adj_comm G]
  refine ⟨U,hsub,hcard,fun G hG => ?_⟩
  let a : A := ⟨matrix G,by simpa only [hag G] using hG⟩
  have ha : graph a.val = G := hag G
  exact ⟨p a, ha ▸ (hp a).1, fun i => Finset.mem_image.mpr ⟨(a,i),Finset.mem_univ _,rfl⟩⟩

theorem lower_of_boundedOrderTypes {n : ℕ} (hbound : boundedOrderTypes n)
    {Q : Finset Pt45} (hQ : universal45 n Q) : exact45 n ≤ Q.card := by
  classical
  obtain ⟨U, hsub, hcard, hU⟩ := selected_points_card Q hQ
  let m := U.card
  let coord (i : Fin m) : Pt45 := (U.equivFin.symm i).val
  let A := {a : Matrix45 n // planar45 (graph a)}
  let drawing (a : A) := (hU (graph a.val) a.2).choose
  have hdrawing (a : A) : Strict45 (graph a.val) (drawing a) ∧ ∀ i, drawing a i ∈ U :=
    (hU (graph a.val) a.2).choose_spec
  let idx (a : A) (i : Fin n) : Fin m := U.equivFin ⟨drawing a i, (hdrawing a).2 i⟩
  have hidx (a : A) : Function.Injective (idx a) := fun i j h =>
    (hdrawing a).1.1.1 (congrArg Subtype.val (U.equivFin.injective h))
  have hcoord : Function.Injective coord :=
    Subtype.val_injective.comp U.equivFin.symm.injective
  have hstrict (a : A) : Strict45 (graph a.val) (coord ∘ idx a) := by
    have he : coord ∘ idx a = drawing a := by
      funext i
      simp [coord, idx]
    rw [he]
    exact (hdrawing a).1
  obtain ⟨p,hp,hgen,hdraw⟩ := generic_simultaneous (fun a : A => graph a.val)
    idx hidx coord hcoord hstrict
  obtain ⟨q,hq,ht⟩ := hbound m hcard p hp hgen
  apply lower_of_simultaneous_realization (Q := Q)
  refine ⟨Finset.univ.image q, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa [m] using Finset.card_le_card hsub)
  · intro a ha
    let a' : A := ⟨a,ha⟩
    refine ⟨q ∘ idx a', (matrix_graph_score a _).mp
      (score_of_orderType (hidx a') hq (hdraw a') hgen ht), fun i => ?_⟩
    exact Finset.mem_image.mpr ⟨idx a' i,Finset.mem_univ _,rfl⟩

theorem formula_of_boundedOrderTypes {n : ℕ} (hbound : boundedOrderTypes n) :
    (∃ P : Finset Pt45, P.card = exact45 n ∧ universal45 n P) ∧
      ∀ Q : Finset Pt45, universal45 n Q → exact45 n ≤ Q.card :=
  ⟨attained_of_grid_realization n (grid_of_boundedOrderTypes hbound),
   fun _ => lower_of_boundedOrderTypes hbound⟩

end IntegerDrawing
