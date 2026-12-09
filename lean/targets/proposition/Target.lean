import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open scoped BigOperators

noncomputable def boundedGiniMean {n : ℕ} (r s : ℝ) (x : Fin n → ℝ) : ℝ :=
  if r = s then
    Real.exp ((∑ i, x i ^ r * Real.log (x i)) / (∑ i, x i ^ r))
  else
    ((∑ i, x i ^ r) / (∑ i, x i ^ s)) ^ (1 / (r - s))

def boundedGiniOneUpper (n : ℕ) (a b : ℝ) : Fin n → ℝ :=
  fun i => if (i : ℕ) + 1 = n then b else a

def boundedGiniOneLower (n : ℕ) (a b : ℝ) : Fin n → ℝ :=
  fun i => if (i : ℕ) = 0 then a else b

/-- Grünwald and Páles, arXiv:2408.07658v1, Conjecture 1, with the open intervals of §1. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (_ : 3 ≤ n) (a b : ℝ) (_ : 0 < a) (_ : a < b) (r s p q : ℝ),
    (∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Ioo a b) →
      boundedGiniMean r s x ≤ boundedGiniMean p q x) ↔
    (r + s ≤ p + q ∧
      boundedGiniMean r s (boundedGiniOneUpper n a b) ≤
        boundedGiniMean p q (boundedGiniOneUpper n a b) ∧
      boundedGiniMean r s (boundedGiniOneLower n a b) ≤
        boundedGiniMean p q (boundedGiniOneLower n a b))
