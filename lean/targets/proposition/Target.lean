import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [DecidableEq V] (root : V) (newVertex : ℕ → Finset V → V),
    Function.Injective (Function.uncurry newVertex) →
    (∀ s σ, newVertex s σ ≠ root) →
    ∀ n : ℕ, 3 ≤ n →
      let C : Finset (Finset V) :=
        Nat.rec (motive := fun _ => Finset (Finset V)) {{root}}
          (fun s previous =>
            previous ∪ previous.biUnion (fun σ =>
              σ.powerset.image (fun β => insert (newVertex (s + 1) σ) β))) n
      let degree : Finset V → ℕ := fun τ =>
        (C.filter (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card + 1)).card
      let multiplicity : ℕ → ℕ := fun k =>
        (C.filter (fun τ => τ.card = n - 1 ∧ degree τ = k)).card
      24 * multiplicity 0 = (n - 2) * (n - 1) * n * (3 * n + 11) ∧
      2 * multiplicity 1 = n * (n ^ 2 + n - 4) ∧
      2 * multiplicity 2 = (n - 1) * n ∧
      multiplicity 3 = n ∧
      ∀ k : ℕ, 3 < k → multiplicity k = 0
