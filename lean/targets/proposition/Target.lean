import Mathlib

open Filter Topology
open scoped Classical

abbrev GKWPoint (q d : ℕ) := Fin d → Fin q

def gkwCube {q d : ℕ} (B : Set (GKWPoint q d)) (r : ℕ) : Prop :=
  ∃ (S : Finset (Fin d)) (a : GKWPoint q d),
    S.card = r ∧ B = {x | ∀ i, i ∉ S → x i = a i}

def gkwPartitions (q d : ℕ) (D : Set ℕ) (A : Set (GKWPoint q d)) :=
  {P : Set (Set (GKWPoint q d)) |
    (∀ B ∈ P, ∃ r ∈ D, gkwCube B r) ∧
    P.Pairwise Disjoint ∧ ⋃₀ P = A}

noncomputable def gkwF (q d : ℕ) (D : Set ℕ) : ℝ :=
  (gkwPartitions q d D Set.univ).ncard

noncomputable def gkwN (d : ℕ) : ℝ := (2 : ℝ)^(d-1)

def wishpool_target_prop : Prop :=
  ∀ k r : ℕ, 0 < k → 0 < r → ∀ D : Set ℕ, D ⊆ Set.Icc 1 k →
    ∀ A : Set (Set (Set (GKWPoint 2 k))), A.Nonempty →
    A ⊆ gkwPartitions 2 k (insert 0 D) Set.univ →
    let a := fun S : Set (GKWPoint 2 k) =>
      ({P ∈ A | {v | {v} ∈ P} = S}.ncard : ℝ)
    let K := ({S | 0 < a S}.ncard : ℝ)
    let B := ∑ S : Set (GKWPoint 2 k), a S ^ (2^r : ℕ)
    gkwF 2 (k+r) (insert r D) ≥ B ∧
      B ≥ (A.ncard : ℝ) ^ (2^r : ℕ) / K ^ (2^r - 1 : ℕ)
