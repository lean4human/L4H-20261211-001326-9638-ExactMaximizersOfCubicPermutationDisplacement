import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let score := fun p : Equiv.Perm (Fin n) =>
      Finset.sum Finset.univ (fun i : Fin n => ((i.val : ℤ) - ((p i).val : ℤ)) ^ 3)
    let shiftReverse := fun (s : ℕ) (p : Equiv.Perm (Fin n)) =>
      ∀ i : Fin n, (p i).val = if i.val < n - s then i.val + s else n - 1 - i.val
    let optimalParameter := fun s : ℕ =>
      1 ≤ s ∧ s ≤ n / 2 ∧ n ≤ 4 * s + 2 ∧ 4 * s ≤ n + 2
    let t : ℕ := (n + 2) / 4
    let m : ℤ := (n : ℤ) - (t : ℤ)
    let maximum : ℤ := (t : ℤ) * m * (m ^ 2 - 1)
    (∃ p : Equiv.Perm (Fin n), score p = maximum) ∧
      (∀ p : Equiv.Perm (Fin n), score p ≤ maximum) ∧
      (∀ s : ℕ,
        (1 ≤ s ∧ s ≤ n / 2 ∧
          ∃ p : Equiv.Perm (Fin n), shiftReverse s p ∧ score p = maximum) ↔
        optimalParameter s) ∧
      (∀ p : Equiv.Perm (Fin n),
        score p = maximum ↔ n ≤ 2 ∨ ∃ s : ℕ, optimalParameter s ∧ shiftReverse s p)
