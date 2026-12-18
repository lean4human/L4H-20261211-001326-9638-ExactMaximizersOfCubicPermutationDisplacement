import Mathlib

namespace Cubic

def F (s b x : ℤ) : ℤ := (x+s)*(x+s-b)*(x-2*s+b)

def g (s b x : ℤ) : ℤ := max 0 (F s b x)

def tight (n s b i j : ℤ) : Prop :=
  2 * F s b (i-j) = g s b (2*i-n+1) + g s b (n-1-2*j)

private lemma low {s b x : ℤ} (hb : b = 0 ∨ b = 1) (hx : x ≤ 2*s-b) :
    F s b x ≤ 0 := by
  have hp : 0 ≤ (x+s)*(x+s-b) := by
    by_cases h : x+s ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  exact mul_nonpos_of_nonneg_of_nonpos hp (by omega)

private lemma high {s b x : ℤ} (hs : 1 ≤ s) (hb : b = 0 ∨ b = 1)
    (hx : 2*s-b < x) : 0 < F s b x := by
  exact mul_pos (mul_pos (by omega) (by omega)) (by omega)

private lemma g_zero {s b x : ℤ} (hs : 1 ≤ s) (hb : b = 0 ∨ b = 1) :
    g s b x = 0 ↔ x ≤ 2*s-b := by
  constructor
  · intro h
    by_contra! hx
    exact (high hs hb hx).not_ge ((le_max_right 0 (F s b x)).trans (le_of_eq h))
  · exact fun h => max_eq_left (low hb h)

private lemma balance (n s b i j : ℤ) :
    F s b (2*i-n+1) + F s b (n-1-2*j) =
      2 * F s b (i-j) + 6 * (i-j) * (i+j-n+1)^2 := by
  unfold F
  ring

theorem row_le {n s b i j : ℤ} (hs : 1 ≤ s) (hb : b = 0 ∨ b = 1) :
    2 * F s b (i-j) ≤ g s b (2*i-n+1) + g s b (n-1-2*j) := by
  by_cases hx : i-j ≤ 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by decide) (low hb (by omega)))
      (add_nonneg (le_max_left _ _) (le_max_left _ _))
  have hp : 0 ≤ 6 * (i-j) * (i+j-n+1)^2 :=
    mul_nonneg (by omega) (sq_nonneg _)
  calc
    _ ≤ F s b (2*i-n+1) + F s b (n-1-2*j) := by rw [balance]; exact le_add_of_nonneg_right hp
    _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

theorem tight_iff {n s b i j : ℤ} (hs : 1 ≤ s) (hb : b = 0 ∨ b = 1) (hb' : b < s) :
    tight n s b i j ↔ (j = n-1-i ∧ 2*i-n+1 ≥ 2*s-b) ∨
      ((j = i+s ∨ j = i+s-b) ∧ 2*i-n+1 ≤ 2*s-b ∧ n-1-2*j ≤ 2*s-b) := by
  unfold tight
  constructor
  · intro h
    have hy : 0 ≤ g s b (2*i-n+1) := le_max_left _ _
    have hz : 0 ≤ g s b (n-1-2*j) := le_max_left _ _
    have hf : 0 ≤ F s b (i-j) := by omega
    by_cases ht : i-j < 2*s-b
    · right
      have he := hf.antisymm (low hb ht.le)
      have hzero : F s b (i-j) = 0 := he.symm
      refine ⟨?_, (g_zero hs hb).mp (by omega), (g_zero hs hb).mp (by omega)⟩
      simp only [F, mul_eq_zero] at hzero
      omega
    · left
      have hp : 0 < 6 * (i-j) := by omega
      have hhi : F s b (2*i-n+1) + F s b (n-1-2*j) ≤ 2 * F s b (i-j) := by
        rw [h]
        exact add_le_add (le_max_right _ _) (le_max_right _ _)
      rw [balance] at hhi
      have hsq : (i+j-n+1)^2 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by omega : 6 * (i-j) * (i+j-n+1)^2 ≤ 0) hp
      have hzero := sq_eq_zero_iff.mp (hsq.antisymm (sq_nonneg _))
      omega
  · rintro (⟨hj, ht⟩ | ⟨hj, hy, hz⟩)
    · have h0 : 0 ≤ F s b (2*i-n+1) := by
        unfold F
        exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      rw [show i-j = 2*i-n+1 by omega, show n-1-2*j = 2*i-n+1 by omega]
      unfold g
      rw [max_eq_right h0, two_mul]
    · rw [(g_zero hs hb).mpr hy, (g_zero hs hb).mpr hz]
      have h0 : F s b (i-j) = 0 := by
        simp only [F, mul_eq_zero]
        omega
      rw [h0, mul_zero, add_zero]



def score {n : ℕ} (p : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i : Fin n, ((i.val : ℤ) - ((p i).val : ℤ)) ^ 3

def shifted {n : ℕ} (s : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (p i).val = if i.val < n - s then i.val + s else n - 1 - i.val

private theorem sum_odd_cubes (a : ℤ) (s : ℕ) :
    ∑ j ∈ Finset.range s, (a + 2 * (j : ℤ) + 1) ^ 3 =
      (s : ℤ) * (a + s) * ((a + s) ^ 2 + (s : ℤ) ^ 2 - 1) := by
  let F (j : ℕ) : ℤ := (j : ℤ) * (a + j) * ((a + j) ^ 2 + (j : ℤ) ^ 2 - 1)
  calc
    _ = ∑ j ∈ Finset.range s, (F (j + 1) - F j) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [F]
      ring
    _ = F s - F 0 := Finset.sum_range_sub F s
    _ = _ := by simp [F]

theorem score_shifted {n s : ℕ} {p : Equiv.Perm (Fin n)} (hs : s ≤ n)
    (h : shifted s p) :
    score p = (s : ℤ) * ((n : ℤ) - s) * (((n : ℤ) - s) ^ 2 - 1) := by
  let f (i : ℕ) : ℤ :=
    if i < n - s then (-(s : ℤ)) ^ 3 else (2 * (i : ℤ) - n + 1) ^ 3
  have term (i : Fin n) : ((i.val : ℤ) - ((p i).val : ℤ)) ^ 3 = f i.val := by
    rw [h i]
    dsimp [f]
    split
    · push_cast
      ring
    · rw [Int.ofNat_sub (by omega : i.val ≤ n - 1), Int.ofNat_sub (by omega : 1 ≤ n)]
      push_cast
      ring
  have hprefix : ∑ i ∈ Finset.range (n - s), f i = ((n : ℤ) - s) * (-(s : ℤ)) ^ 3 := by
    calc
      _ = ∑ _i ∈ Finset.range (n - s), (-(s : ℤ)) ^ 3 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ite_eq_left (Finset.mem_range.mp hi)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Int.ofNat_sub hs]
  have hsuffix (j : ℕ) : f (n - s + j) =
      ((n : ℤ) - 2 * s + 2 * (j : ℤ) + 1) ^ 3 := by
    dsimp [f]
    rw [ite_eq_right (by omega : ¬ n - s + j < n - s), Int.ofNat_sub hs]
    ring
  calc
    score p = ∑ i : Fin n, f i.val := Finset.sum_congr rfl (fun i _ => term i)
    _ = ∑ i ∈ Finset.range n, f i := Fin.sum_univ_eq_sum_range f n
    _ = ∑ i ∈ Finset.range (n - s), f i + ∑ j ∈ Finset.range s, f (n - s + j) := by
      exact (congrArg (fun k => ∑ i ∈ Finset.range k, f i) (Nat.sub_add_cancel hs).symm).trans
        (Finset.sum_range_add f (n - s) s)
    _ = _ := by
      simp_rw [hprefix, hsuffix]
      rw [sum_odd_cubes]
      ring

end Cubic
