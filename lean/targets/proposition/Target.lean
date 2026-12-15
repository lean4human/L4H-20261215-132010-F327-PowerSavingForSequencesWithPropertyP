import Mathlib

def wishpool_target_prop : Prop := (
∃ δ : ℝ, 0 < δ ∧
  ∀ A : Set ℕ,
    A.Infinite →
    (∀ a ∈ A, 0 < a) →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → ¬ (a ∣ b + c)) →
    {N : ℕ | 0 < N ∧
      ((A ∩ Set.Icc 1 N).ncard : ℝ) < (N : ℝ) ^ (1 - δ)}.Infinite
)
