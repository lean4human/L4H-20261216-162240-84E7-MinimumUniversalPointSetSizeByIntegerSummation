import GenericPosition
import GridReduction

namespace IntegerDrawing

def GeneralPosition {m : ℕ} (p : Fin m → Pt45) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orientation (p i) (p j) (p k) ≠ 0

def DisjointEdges {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45) : Prop :=
  ∀ i j k l, G.Adj i j → G.Adj k l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l))

theorem isOpen_disjointEdges {n m : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin m) :
    IsOpen {x : Fin m → Pt45 | DisjointEdges G (x ∘ f)} := by
  classical
  let A (i j k l : Fin n) : Set (Fin m → Pt45) :=
    if G.Adj i j ∧ G.Adj k l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l then
      {x | Disjoint (segment ℝ (x (f i)) (x (f j))) (segment ℝ (x (f k)) (x (f l)))}
    else Set.univ
  have ho (i j k l : Fin n) : IsOpen (A i j k l) := by
    unfold A
    split
    · exact isOpen_disjoint_segments (continuous_apply _) (continuous_apply _)
        (continuous_apply _) (continuous_apply _)
    · exact isOpen_univ
  convert (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l => ho i j k l) using 1
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, DisjointEdges, Function.comp_apply]
  constructor
  · intro h i j k l
    unfold A
    split
    · rename_i hv
      exact h i j k l hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2
    · exact Set.mem_univ _
  · intro h i j k l ha hb h₁ h₂ h₃ h₄
    simpa only [A, Set.mem_ofPred_eq, ite_eq_left (show G.Adj i j ∧ G.Adj k l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
      from ⟨ha,hb,h₁,h₂,h₃,h₄⟩)] using h i j k l

theorem isOpen_injective {m : ℕ} : IsOpen {x : Fin m → Pt45 | Function.Injective x} := by
  classical
  let A (i j : Fin m) : Set (Fin m → Pt45) :=
    if i ≠ j then {x | x i ≠ x j} else Set.univ
  have ho (i j : Fin m) : IsOpen (A i j) := by
    unfold A
    split
    · exact (isClosed_eq (continuous_apply (A := fun _ : Fin m => Pt45) i) (continuous_apply j)).isOpen_compl
    · exact isOpen_univ
  convert (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ho i j) using 1
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h i j
    unfold A
    split
    · rename_i he
      exact fun hh => he (h hh)
    · exact Set.mem_univ _
  · intro h i j he
    by_contra hn
    have hh := h i j
    have hn' : x i ≠ x j := by simpa only [A, ite_eq_left hn, Set.mem_ofPred_eq] using hh
    exact hn' he

theorem strict_of_disjoint_generic {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (hinj : Function.Injective p) (hgen : GeneralPosition p) (hd : DisjointEdges G p) :
    Strict45 G p := by
  apply oriented_drawing hinj hgen
  intro i j k l hij hkl hi hk hik hil hjk hjl
  refine same_side_of_disjoint (hgen i j k hij.ne hik hjk) (hgen i j l hij.ne hil hjl)
    (hgen k l i hkl.ne hik.symm hil.symm) (hgen k l j hkl.ne hjk.symm hjl.symm) ?_
  constructor
  rintro ⟨x,hx⟩
  exact (Set.disjoint_left.mp (hd _ _ _ _ hi hk hik hil hjk hjl)) hx.1 hx.2

theorem generic_simultaneous {n m : ℕ} {ι : Type*} [Finite ι]
    (G : ι → SimpleGraph (Fin n)) (f : ι → Fin n → Fin m)
    (hf : ∀ a, Function.Injective (f a)) (p : Fin m → Pt45) (hpinj : Function.Injective p)
    (hp : ∀ a, Strict45 (G a) (p ∘ f a)) :
    ∃ q : Fin m → Pt45, Function.Injective q ∧ GeneralPosition q ∧
      ∀ a, Strict45 (G a) (q ∘ f a) := by
  classical
  let U : Set (Fin m → Pt45) := {q | Function.Injective q} ∩
    ⋂ a, {q | DisjointEdges (G a) (q ∘ f a)}
  have hu : IsOpen U :=
    isOpen_injective.inter (isOpen_iInter_of_finite fun a => isOpen_disjointEdges (G a) (f a))
  have hpu : p ∈ U := ⟨hpinj, Set.mem_iInter.mpr fun a =>
    fun _ _ _ _ hi hk hik hil hjk hjl => disjoint_drawn_edges (hp a) hi hk hik hil hjk hjl⟩
  obtain ⟨q,hq,hgen⟩ := dense_generic U hu ⟨p,hpu⟩
  exact ⟨q,hq.1,hgen,fun a =>
    strict_of_disjoint_generic (hq.1.comp (hf a))
      (fun i j k hij hik hjk => hgen _ _ _ (fun h => hij (hf a h))
        (fun h => hik (hf a h)) (fun h => hjk (hf a h)))
      (Set.mem_iInter.mp hq.2 a)⟩

end IntegerDrawing
