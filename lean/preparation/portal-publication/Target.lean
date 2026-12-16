import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

abbrev Pt45 := EuclideanSpace ℝ (Fin 2)

def Drawing45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45) : Prop :=
  Function.Injective p ∧
    ∀ u v x y, G.Adj u v → G.Adj x y → s(u,v) ≠ s(x,y) →
      segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆
        p '' (({u,v} : Set (Fin n)) ∩ {x,y})

def Strict45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45) : Prop :=
  Drawing45 G p ∧ ∀ u v, G.Adj u v → ∀ w, p w ∈ segment ℝ (p u) (p v) → w = u ∨ w = v

def planar45 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p, Strict45 G p

def universal45 (n : ℕ) (P : Finset Pt45) : Prop :=
  ∀ G : SimpleGraph (Fin n), planar45 G →
    ∃ p, Strict45 G p ∧ ∀ i, p i ∈ P

abbrev Matrix45 (n : ℕ) := Fin n → Fin n → Bool
abbrev Cell45 (b : ℕ) := Fin b × Fin b
abbrev Map45 (n b : ℕ) := Fin n → Cell45 b
abbrev Batch45 (n b : ℕ) := Matrix45 n → Map45 n b

def slots45 (n : ℕ) : ℕ := n * 2^(n*n)

def side45 (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else
    let r := 2^(2^((slots45 n + 10)^8))
    1024 * (r+1)^2

def det45 {b : ℕ} (p q r : Cell45 b) : ℤ :=
  ((q.1.val : ℤ) - p.1.val) * ((r.2.val : ℤ) - p.2.val) -
  ((q.2.val : ℤ) - p.2.val) * ((r.1.val : ℤ) - p.1.val)

def score45 {n b : ℕ} (a : Matrix45 n) (p : Map45 n b) : ℕ :=
  let test := fun i j k l : Fin n =>
    decide (i ≠ j → p i ≠ p j) &&
    decide (i ≠ j → i ≠ k → j ≠ k → det45 (p i) (p j) (p k) ≠ 0) &&
    decide (i < j → k < l → a i j = true → a k l = true →
      i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      0 < det45 (p i) (p j) (p k) * det45 (p i) (p j) (p l) ∨
      0 < det45 (p k) (p l) (p i) * det45 (p k) (p l) (p j))
  if (List.finRange n).all fun i => (List.finRange n).all fun j =>
     (List.finRange n).all fun k => (List.finRange n).all fun l => test i j k l
  then 1 else 0

def weight45 {n b : ℕ} (a : Matrix45 n) (p : Map45 n b) : ℕ :=
  score45 a p + ∏ q : Map45 n b, (1 - score45 a q)

def used45 {n b : ℕ} (x : Batch45 n b) : ℕ :=
  (Finset.univ.image fun u : Matrix45 n × Fin n => x u.1 u.2).card

def radix45 (n b : ℕ) : ℕ := (b*b)^(slots45 n) + 1

def total45 (n b : ℕ) : ℕ :=
  ∑ x : Batch45 n b,
    (∏ a : Matrix45 n, weight45 a (x a)) * (radix45 n b)^(slots45 n - used45 x)

def exact45 (n : ℕ) : ℕ :=
  slots45 n - Nat.log (radix45 n (side45 n)) (total45 n (side45 n))

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, (∃ P : Finset Pt45, P.card = exact45 n ∧ universal45 n P) ∧
    ∀ Q : Finset Pt45, universal45 n Q → exact45 n ≤ Q.card