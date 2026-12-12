import Mathlib

def wishpool_target_prop : Prop :=
  let isIndependentSet := fun {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) =>
    ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v
  let independentSetCount := fun {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) =>
    Nat.card {s : Finset (Fin n) // s.card = k ∧ isIndependentSet G s}
  ∃ classify : List ℕ → Bool,
    Computable classify ∧
      ∀ (m : ℕ) (π : Equiv.Perm (Fin (m + 1))),
        classify (List.ofFn (fun j : Fin (m + 1) => (π j).val + 1)) = true ↔
          ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
            (∃ color : Fin n → Bool, ∀ u v, G.Adj u v → color u ≠ color v) ∧
            (∃ s : Finset (Fin n), s.card = m + 1 ∧ isIndependentSet G s) ∧
            (∀ s : Finset (Fin n), isIndependentSet G s → s.card ≤ m + 1) ∧
            Monotone (fun j : Fin (m + 1) => independentSetCount G ((π j).val + 1))
