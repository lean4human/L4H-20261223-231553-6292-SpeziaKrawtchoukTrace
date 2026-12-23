import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Choose.Basic

def speziaMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  ∑ k ∈ Finset.range (min i.val j.val + 1),
    (-1 : ℤ) ^ k * (Nat.choose j.val k : ℤ) *
      (Nat.choose (n - 1 - j.val) (i.val - k) : ℤ)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → (speziaMatrix n).trace =
    if n % 2 = 0 then 0 else (2 : ℤ) ^ ((n - 1) / 2)
