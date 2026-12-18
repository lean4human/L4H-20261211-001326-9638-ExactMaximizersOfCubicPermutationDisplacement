import Target
import Cubic.Bounds

open Cubic Finset

variable {n : ℕ}

private noncomputable def model (n s : ℕ) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i =>
    ⟨if i.val < n-s then i.val+s else n-1-i.val, by split <;> omega⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j h
    have e := congrArg Fin.val h
    simp only [f] at e
    apply Fin.ext
    split_ifs at e <;> omega))

private theorem model_spec (n s : ℕ) : shifted s (model n s) := fun _ => rfl

private theorem ordered_eq {p q : Equiv.Perm (Fin n)}
    (h : ∀ i, (p i).val ≤ (q i).val) : p = q := by
  have e : (∑ i, (p i).val) = ∑ i, (q i).val := by
    rw [Equiv.sum_comp p Fin.val, Equiv.sum_comp q Fin.val]
  ext i
  exact (sum_eq_sum_iff_of_le (fun i _ => h i)).mp e i (mem_univ _)

private def good (n s : ℕ) := 1 ≤ s ∧ s ≤ n/2 ∧ n ≤ 4*s+2 ∧ 4*s ≤ n+2

private def matched (t b : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, tight n t b i.val (p i).val

private theorem good_matched {t b s : ℕ} {p : Equiv.Perm (Fin n)} (hn : 3 ≤ n)
    (ht : t = (n+2)/4) (hb : b = if 4*t = n+2 then 1 else 0)
    (hs : good n s) (hp : shifted s p) : matched t b p := by
  unfold good at hs
  intro i
  have h := hp i
  split at hb <;> rw [tight_iff (by omega) (by omega) (by omega)] <;>
    split at h <;> omega

private theorem shape {t b : ℕ} {p : Equiv.Perm (Fin n)} (hn : 3 ≤ n)
    (ht : t = (n+2)/4) (hb : b = if 4*t = n+2 then 1 else 0)
    (hp : matched t b p) : ∃ s, good n s ∧ shifted s p := by
  have row (i : Fin n) := (tight_iff (s := (t : ℤ)) (b := (b : ℤ))
    (by split at hb <;> omega) (by split at hb <;> omega)
    (by split at hb <;> omega)).mp (hp i)
  by_cases up : ∀ i : Fin n, (p i).val ≤ (model n t i).val
  · exact ⟨t, by unfold good; omega, (ordered_eq up).symm ▸ model_spec n t⟩
  push Not at up
  obtain ⟨i, hi⟩ := up
  rw [model_spec n t i] at hi
  have hr := row i
  have tie : 4*t = n+2 ∧ i.val = n-t ∧ b = 1 := by
    split at hb <;> split at hi <;> omega
  have down : ∀ j : Fin n, (model n (t-1) j).val ≤ (p j).val := by
    intro j
    rw [model_spec n (t-1) j]
    have h := row j
    by_cases he : i = j
    · subst j
      split at hi <;> split <;> omega
    · have hne : i.val ≠ j.val := fun e => he (Fin.ext e)
      split <;> omega
  exact ⟨t-1, by unfold good; omega, (ordered_eq down) ▸ model_spec n (t-1)⟩

private theorem zero_diff (p : Equiv.Perm (Fin n)) :
    (∑ i, ((i.val : ℤ) - (p i).val)) = 0 := by
  rw [sum_sub_distrib, Equiv.sum_comp p (fun i => (i.val : ℤ)), sub_self]

private theorem tilted (p : Equiv.Perm (Fin n)) (s b : ℤ) :
    (∑ i, 2 * F s b ((i.val : ℤ) - (p i).val)) =
      2 * score p + ∑ _i : Fin n, 2 * F s b 0 := by
  let d := 2 * (b^2-3*b*s+3*s^2)
  calc
    _ = ∑ i, (2 * ((i.val : ℤ) - (p i).val)^3 + 2 * F s b 0 -
            d * ((i.val : ℤ) - (p i).val)) := by
      refine sum_congr rfl fun i _ => ?_
      unfold F d
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum _ _ d, zero_diff, mul_zero, sub_zero,
        ← mul_sum]
      rfl

private theorem comparison {t b : ℕ} (ht : 1 ≤ t) (hb : b = 0 ∨ b = 1)
    {q : Equiv.Perm (Fin n)} (hq : matched t b q) (p : Equiv.Perm (Fin n)) :
    score p ≤ score q ∧ (score p = score q ↔ matched t b p) := by
  let L (r : Equiv.Perm (Fin n)) (i : Fin n) := 2 * F t b ((i.val : ℤ) - (r i).val)
  let U (i : Fin n) := g t b (2*(i.val : ℤ)-n+1)
  let V (i : Fin n) := g t b ((n : ℤ)-1-2*i.val)
  let R (r : Equiv.Perm (Fin n)) (i : Fin n) := U i + V (r i)
  have h (i) (_ : i ∈ (univ : Finset (Fin n))) : L p i ≤ R p i :=
    row_le (by omega) (by omega)
  have e : (∑ i, R p i) = ∑ i, L q i := by
    calc
      _ = ∑ i, R q i := by
        simp only [R, sum_add_distrib, Equiv.sum_comp p V, Equiv.sum_comp q V]
      _ = _ := sum_congr rfl (fun i _ => (hq i).symm)
  have hle := sum_le_sum h
  have heq : (∑ i, L p i) = (∑ i, R p i) ↔ matched t b p := by
    rw [sum_eq_sum_iff_of_le h]
    exact ⟨fun a i => a i (mem_univ _), fun a i _ => a i⟩
  rw [e] at hle heq
  unfold L at hle heq
  rw [tilted, tilted] at hle heq
  refine ⟨by omega, ?_⟩
  rw [← heq]
  omega

private theorem small (hn : n ≤ 2) (p : Equiv.Perm (Fin n)) : score p = 0 := by
  refine Eq.trans ?_ (zero_diff p)
  apply sum_congr rfl
  intro i _
  have h : (i.val : ℤ) - (p i).val = -1 ∨
      (i.val : ℤ) - (p i).val = 0 ∨ (i.val : ℤ) - (p i).val = 1 := by omega
  rcases h with h | h | h <;> rw [h] <;> norm_num

private theorem unique_shift {s r : ℕ} {p : Equiv.Perm (Fin n)}
    (hn : 3 ≤ n) (hs : s ≤ n/2) (hr : r ≤ n/2)
    (hp : shifted s p) (hp' : shifted r p) : s = r := by
  let i : Fin n := ⟨0, by omega⟩
  have a := hp i
  have b := hp' i
  have h : i.val = 0 := rfl
  split at a <;> split at b <;> omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n hn
  let t := (n+2)/4
  let b : ℕ := if 4*t = n+2 then 1 else 0
  let M := (t : ℤ) * ((n : ℤ) - t) * (((n : ℤ)-t)^2-1)
  change (∃ p : Equiv.Perm (Fin n), score p = M) ∧
    (∀ p : Equiv.Perm (Fin n), score p ≤ M) ∧
    (∀ s : ℕ, (1 ≤ s ∧ s ≤ n/2 ∧
      ∃ p : Equiv.Perm (Fin n), shifted s p ∧ score p = M) ↔ good n s) ∧
    (∀ p : Equiv.Perm (Fin n), score p = M ↔ n ≤ 2 ∨ ∃ s, good n s ∧ shifted s p)
  have spec : score (model n t) = M :=
    score_shifted (by unfold t; omega) (model_spec n t)
  refine ⟨⟨_, spec⟩, ?_⟩
  by_cases h : n ≤ 2
  · have z (p : Equiv.Perm (Fin n)) : score p = M :=
      (small h p).trans ((small h (model n t)).symm.trans spec)
    refine ⟨fun p => (z p).le, ?_, fun p => ⟨fun _ => Or.inl h, fun _ => z p⟩⟩
    intro s
    constructor
    · rintro ⟨a, d, _⟩
      unfold good
      omega
    · rintro ⟨a, d, _⟩
      exact ⟨a, d, model n s, model_spec n s, z _⟩
  have ht : good n t := by unfold good t; omega
  have hb : b = 0 ∨ b = 1 := by unfold b; split <;> omega
  have hq : matched t b (model n t) :=
    good_matched (by omega) rfl rfl ht (model_spec n t)
  have test (p : Equiv.Perm (Fin n)) : score p ≤ M ∧ (score p = M ↔ matched t b p) := by
    rw [← spec]
    exact comparison ht.1 hb hq p
  refine ⟨fun p => (test p).1, ?_, ?_⟩
  · intro s
    constructor
    · rintro ⟨_, hs, p, hp, he⟩
      obtain ⟨r, hr, hp'⟩ := shape (by omega) rfl rfl ((test p).2.mp he)
      exact (unique_shift (by omega) hs hr.2.1 hp hp').symm ▸ hr
    · intro hs
      exact ⟨hs.1, hs.2.1, model n s, model_spec n s,
        (test _).2.mpr (good_matched (by omega) rfl rfl hs (model_spec n s))⟩
  · intro p
    rw [(test p).2, or_iff_right h]
    exact ⟨shape (by omega) rfl rfl,
      fun ⟨s, hs, hp⟩ => good_matched (by omega) rfl rfl hs hp⟩
