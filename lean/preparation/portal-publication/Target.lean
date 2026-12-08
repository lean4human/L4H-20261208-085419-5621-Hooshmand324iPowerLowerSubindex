import Mathlib.SetTheory.Cardinal.Order

open Cardinal

/-- The nonnegative integer bases raised to the fixed exponent k. -/
def Hooshmand324iLower.powers (k : ℕ) : Set ℤ :=
  Set.range (fun m : ℕ => (m : ℤ) ^ k)

/-- A right packing is direct addition on the ordered product A × B. -/
def Hooshmand324iLower.direct (A B : Set ℤ) : Prop :=
  Function.Injective (fun p : A × B => (p.1 : ℤ) + (p.2 : ℤ))

/-- A right subfactor is an inclusion-maximal direct right packing. -/
def Hooshmand324iLower.rightSubfactor (A B : Set ℤ) : Prop :=
  direct A B ∧ ∀ C : Set ℤ, B ⊆ C → direct A C → C ⊆ B

/-- The infimum of the cardinalities of all right subfactors. -/
noncomputable def Hooshmand324iLower.lowerIndex (A : Set ℤ) : Cardinal :=
  sInf {c | ∃ B : Set ℤ, rightSubfactor A B ∧ Cardinal.mk B = c}

/-- Hooshmand, arXiv:2604.08724v1, Problem 3.24(i), lower subindex. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Hooshmand324iLower.lowerIndex (Hooshmand324iLower.powers k) =
      if k = 1 then 1 else if k = 2 then 2 else ℵ₀
