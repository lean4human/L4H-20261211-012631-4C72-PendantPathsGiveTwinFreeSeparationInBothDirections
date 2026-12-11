import Mathlib

-- note.tex, Sections 1 and 3. M_e = D - e A.
noncomputable def spectralMatrix {V : Type} [Fintype V]
    (G : SimpleGraph V) (e : ℝ) : Matrix V V ℝ := by
  classical
  exact G.degMatrix ℝ - e • G.adjMatrix ℝ

-- note.tex, Section 3. Algebraic eigenvalue multiplicity for the real symmetric matrices.
noncomputable def eigenMultiplicity {V : Type} [Fintype V]
    (G : SimpleGraph V) (e eigenvalue : ℝ) : ℕ := by
  classical
  exact (spectralMatrix G e).charpoly.rootMultiplicity eigenvalue

-- note.tex, Section 1. The largest eigenvalue multiplicity.
noncomputable def maxMultiplicity {V : Type} [Fintype V]
    (G : SimpleGraph V) (e : ℝ) : ℕ :=
  sSup (Set.range (eigenMultiplicity G e))

-- note.tex, Section 1. The minimum size of a set of vertices that distinguishes distance profiles.
noncomputable def metricDimension {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧
    ∀ u v : V, u ≠ v → ∃ w ∈ S, G.dist u w ≠ G.dist v w}

-- note.tex, Section 1. Distinct vertices are twins if their neighborhoods agree away from each other.
def twinFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ w : V, w ≠ u ∧ w ≠ v ∧ ¬ (G.Adj u w ↔ G.Adj v w)

-- note.tex, Section 10. K_{1,3,3} has edges precisely between different parts.
def completeTripartite133 : SimpleGraph (Fin 7) :=
  let part := fun v : Fin 7 => if v.val = 0 then 0 else if v.val ≤ 3 then 1 else (2 : ℕ)
  SimpleGraph.fromRel fun u v => part u ≠ part v

-- note.tex, Section 10. K_2 joined to the disjoint edges {2,3} and {4,5}.
def joinWithTwoEdges : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v => u.val < 2 ∨ v.val < 2 ∨ u.val / 2 = v.val / 2

-- note.tex, Section 10. Depth zero carries H. Each fiber has consecutive-depth edges.
def pendantPaths {V : Type} (H : SimpleGraph V) (t : ℕ) :
    SimpleGraph (V × Fin (t + 1)) :=
  SimpleGraph.fromRel fun u v =>
    (u.2.val = 0 ∧ v.2.val = 0 ∧ H.Adj u.1 v.1) ∨
    (u.1 = v.1 ∧ u.2.val + 1 = v.2.val)

-- note.tex, Section 10. P_{t+1} has t edges between consecutive depths.
def depthPath (t : ℕ) : SimpleGraph (Fin (t + 1)) :=
  SimpleGraph.fromRel fun i j => i.val + 1 = j.val

-- note.tex, Section 10. The block for base eigenvalue μ is X(P_{t+1}) + μE_{00}.
noncomputable def pathBlock (t : ℕ) (e μ : ℝ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
  spectralMatrix (depthPath t) e + Matrix.diagonal (fun i => if i = 0 then μ else 0)

-- note.tex, Section 10. Simple block spectra are disjoint and repeat with base multiplicity.
def rootedSpectrum {V : Type} [Fintype V] (H : SimpleGraph V) (t : ℕ) (e : ℝ) : Prop :=
  let base := eigenMultiplicity H e
  let lifted := eigenMultiplicity (pendantPaths H t) e
  let block := fun μ value => (pathBlock t e μ).charpoly.rootMultiplicity value
  (∀ μ : ℝ, 0 < base μ → ∀ value : ℝ, block μ value ≤ 1) ∧
  (∀ μ ν : ℝ, 0 < base μ → 0 < base ν → μ ≠ ν →
    ∀ value : ℝ, 0 < block μ value → block ν value = 0) ∧
  (∀ μ : ℝ, 0 < base μ → ∀ value : ℝ, 0 < block μ value → lifted value = base μ) ∧
  (∀ value : ℝ, 0 < lifted value → ∃ μ : ℝ, 0 < base μ ∧ 0 < block μ value)

def wishpool_target_prop : Prop :=
  (∀ t : ℕ, 1 ≤ t →
    let first := pendantPaths completeTripartite133 t
    let second := pendantPaths joinWithTwoEdges t
    first.Connected ∧ twinFree first ∧ metricDimension first = 4 ∧
    maxMultiplicity first 1 = 4 ∧ maxMultiplicity first (-1) = 5 ∧
    second.Connected ∧ twinFree second ∧ metricDimension second = 3 ∧
    maxMultiplicity second 1 = 2 ∧ maxMultiplicity second (-1) = 3 ∧
    (∀ e : ℝ, (e = 1 ∨ e = -1) →
      rootedSpectrum completeTripartite133 t e ∧ rootedSpectrum joinWithTwoEdges t e)) ∧
  (∀ s t : ℕ, 1 ≤ s → 1 ≤ t → s ≠ t →
    ¬ Nonempty (pendantPaths completeTripartite133 s ≃g pendantPaths completeTripartite133 t) ∧
    ¬ Nonempty (pendantPaths joinWithTwoEdges s ≃g pendantPaths joinWithTwoEdges t))
