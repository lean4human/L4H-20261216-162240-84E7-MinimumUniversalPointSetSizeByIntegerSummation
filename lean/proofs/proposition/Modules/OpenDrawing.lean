import SegmentCrossing
import Mathlib.Topology.Maps.Proper.Basic

namespace IntegerDrawing

abbrev Parameter := Set.Icc (0 : ℝ) 1

noncomputable def mix (a b : Pt45) (t : Parameter) : Pt45 :=
  (1 - (t : ℝ)) • a + (t : ℝ) • b

theorem mix_mem (a b : Pt45) (t : Parameter) : mix a b t ∈ segment ℝ a b :=
  ⟨1 - (t : ℝ), t, sub_nonneg.mpr t.2.2, t.2.1,
    by ring, rfl⟩

theorem segment_exists_mix {a b x : Pt45} (h : x ∈ segment ℝ a b) :
    ∃ t : Parameter, mix a b t = x := by
  obtain ⟨s,t,hs,ht,hst,hm⟩ := h
  refine ⟨⟨t, ht, by linarith⟩, ?_⟩
  change (1-t) • a + t • b = x
  rwa [show 1-t=s by linarith]

theorem continuous_mix {A : Type*} [TopologicalSpace A] {a b : A → Pt45}
    {t : A → Parameter} (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    Continuous (fun x => mix (a x) (b x) (t x)) := by
  have ht' : Continuous ((↑) ∘ t : A → ℝ) := continuous_subtype_val.comp ht
  exact ((continuous_const.sub ht').smul ha).add (ht'.smul hb)

theorem isOpen_disjoint_segments {A : Type*} [TopologicalSpace A] {a b c d : A → Pt45}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    IsOpen {x | Disjoint (segment ℝ (a x) (b x)) (segment ℝ (c x) (d x))} := by
  let Z : Set (A × (Parameter × Parameter)) := {x |
    mix (a x.1) (b x.1) x.2.1 = mix (c x.1) (d x.1) x.2.2}
  have hZ : IsClosed Z := isClosed_eq (continuous_mix (ha.comp continuous_fst)
    (hb.comp continuous_fst) continuous_snd.fst) (continuous_mix (hc.comp continuous_fst)
    (hd.comp continuous_fst) continuous_snd.snd)
  have hC := (isClosedMap_fst_of_compactSpace (X := A) (Y := Parameter × Parameter)) Z hZ
  convert hC.isOpen_compl using 1
  ext x
  change Disjoint _ _ ↔ x ∉ Prod.fst '' Z
  rw [Set.disjoint_left]
  constructor
  · rintro h ⟨⟨_,s,t⟩, he, rfl⟩
    exact h (mix_mem _ _ _) (he.symm ▸ mix_mem _ _ _)
  · intro h z hz hz'
    obtain ⟨s,hs⟩ := segment_exists_mix hz
    obtain ⟨t,ht⟩ := segment_exists_mix hz'
    exact h ⟨(x,s,t), hs.trans ht.symm, rfl⟩

theorem disjoint_drawn_edges {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Pt45}
    (h : Strict45 G p) {i j k l : Fin n} (hi : G.Adj i j) (hk : G.Adj k l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have hn : s(i,j) ≠ s(k,l) := fun he =>
    (Sym2.eq_iff.mp he).elim (fun h => hik h.1) (fun h => hil h.1)
  obtain ⟨w,⟨hw₁,hw₂⟩,_⟩ := h.1.2 i j k l hi hk hn ⟨hz,hz'⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
  rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
  · exact hik h
  · exact hil h
  · exact hjk h
  · exact hjl h

end IntegerDrawing
