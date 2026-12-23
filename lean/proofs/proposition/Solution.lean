import Target
import Mathlib.Tactic.Ring

private def F (N d : ℕ) : ℤ :=
  if d ≤ N then
    ∑ k ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ k * (Nat.choose d k : ℤ) * (Nat.choose (N - d) (d - k) : ℤ)
  else 0

private def B (N d : ℕ) : ℤ :=
  if d = 0 then (if N = 0 then 1 else 0)
  else if N = d then (-1 : ℤ) ^ d
  else if d < N then
    ∑ k ∈ Finset.range d,
      (-1 : ℤ) ^ k * (Nat.choose d k : ℤ) * (Nat.choose (N - d - 1) (d - 1 - k) : ℤ)
  else 0

private def S (N : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (N + 1), F N d

private lemma F_zero (N : ℕ) : F N 0 = 1 := by
  simp [F]

private lemma F_gt {N d : ℕ} (h : N < d) : F N d = 0 := by
  have h' : ¬ d ≤ N := Nat.not_le.mpr h
  simp [F, h']

private lemma F_diag (N : ℕ) : F N N = (-1 : ℤ) ^ N := by
  simp only [F, le_refl, ↓reduceIte, Nat.sub_self]
  rw [Finset.sum_range_succ]
  have hzero : ∑ x ∈ Finset.range N,
      (-1 : ℤ) ^ x * (Nat.choose N x : ℤ) * (Nat.choose 0 (N - x) : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hlt : x < N := Finset.mem_range.mp hx
    have hpos : 0 < N - x := Nat.sub_pos_of_lt hlt
    have hc : Nat.choose 0 (N - x) = 0 := Nat.choose_eq_zero_of_lt hpos
    simp [hc]
  rw [hzero, zero_add, Nat.sub_self, Nat.choose_self, Nat.choose_zero_right]
  ring

private lemma F_sub_F {N : ℕ} (hN : 1 ≤ N) (d : ℕ) :
    F N d - F (N - 1) d = B N d := by
  by_cases hd0 : d = 0
  · subst hd0
    have hN0 : N ≠ 0 := by omega
    simp [F_zero, B, hN0]
  · by_cases hlt : N < d
    · have h1 : F N d = 0 := F_gt hlt
      have h2 : F (N - 1) d = 0 := F_gt (by omega)
      have hne : N ≠ d := by omega
      have hnl : ¬ d < N := by omega
      simp [h1, h2, B, hd0, hne, hnl]
    · by_cases heq : N = d
      · subst heq
        have h2 : F (N - 1) N = 0 := F_gt (by omega)
        simp [F_diag, h2, B, hd0]
      · have hdN : d < N := by omega
        have hdle1 : d ≤ N := by omega
        have hdle2 : d ≤ N - 1 := by omega
        have hne : N ≠ d := by omega
        simp only [F, hdle1, hdle2, ↓reduceIte, B, hd0, hne, hdN]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have htail :
            (-1 : ℤ) ^ d * (Nat.choose d d : ℤ) * (Nat.choose (N - d) (d - d) : ℤ) =
            (-1 : ℤ) ^ d * (Nat.choose d d : ℤ) * (Nat.choose (N - 1 - d) (d - d) : ℤ) := by
          simp
        rw [htail]
        have hsub : ∀ (a b c : ℤ), (a + c) - (b + c) = a - b := fun a b c => by ring
        rw [hsub, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        have hkd : k < d := Finset.mem_range.mp hk
        have h1 : N - d = (N - d - 1) + 1 := by omega
        have h2 : N - 1 - d = N - d - 1 := by omega
        have h3 : d - k = (d - 1 - k) + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ]
        push_cast
        ring

private lemma B_recurrence {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    B N d = -B (N - 1) (d - 1) + F (N - 2) (d - 1) := by
  have hd0 : d ≠ 0 := by omega
  by_cases hlt : N < d
  · have h1 : B N d = 0 := by
      have hne : N ≠ d := by omega
      have hnl : ¬ d < N := by omega
      simp [B, hd0, hne, hnl]
    have h2 : B (N - 1) (d - 1) = 0 := by
      by_cases hd1 : d - 1 = 0
      · have hN1 : N - 1 ≠ 0 := by omega
        simp [B, hd1, hN1]
      · have hne : N - 1 ≠ d - 1 := by omega
        have hnl : ¬ d - 1 < N - 1 := by omega
        simp [B, hd1, hne, hnl]
    have h3 : F (N - 2) (d - 1) = 0 := F_gt (by omega)
    simp [h1, h2, h3]
  · by_cases heq : N = d
    · subst heq
      have hd1 : N - 1 ≠ 0 := by omega
      have h1 : B N N = (-1 : ℤ) ^ N := by simp [B, hd0]
      have h2 : B (N - 1) (N - 1) = (-1 : ℤ) ^ (N - 1) := by simp [B, hd1]
      have h3 : F (N - 2) (N - 1) = 0 := F_gt (by omega)
      rw [h1, h2, h3, add_zero]
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1]
      rw [pow_succ]
      ring
    · have hdN : d < N := by omega
      by_cases hd1 : d = 1
      · subst hd1
        have hN1 : N - 1 ≠ 0 := by omega
        have hne : N ≠ 1 := by omega
        have h1 : B N 1 = 1 := by
          simp [B, hne, hdN]
        have h2 : B (N - 1) 0 = 0 := by simp [B, hN1]
        have h3 : F (N - 2) 0 = 1 := F_zero (N - 2)
        rw [h1, h2, h3]
        ring
      · have hd2 : 2 ≤ d := by omega
        have hd1ne : d - 1 ≠ 0 := by omega
        have hne : N ≠ d := by omega
        have hne1 : N - 1 ≠ d - 1 := by omega
        have hdN1 : d - 1 < N - 1 := by omega
        have hdN2 : d - 1 ≤ N - 2 := by omega
        have hd_eq : d = (d - 1) + 1 := by omega
        have hBN : B N d = ∑ k ∈ Finset.range ((d - 1) + 1),
            (-1 : ℤ) ^ k * (Nat.choose d k : ℤ) * (Nat.choose (N - d - 1) (d - 1 - k) : ℤ) := by
          simp only [B, hd0, hne, hdN, ↓reduceIte]
          rw [← hd_eq]
        have hBN1 : B (N - 1) (d - 1) = ∑ j ∈ Finset.range (d - 1),
            (-1 : ℤ) ^ j * (Nat.choose (d - 1) j : ℤ) *
              (Nat.choose (N - d - 1) (d - 2 - j) : ℤ) := by
          simp only [B, hd1ne, hne1, hdN1, ↓reduceIte]
          apply Finset.sum_congr rfl
          intro j _
          have ha : N - 1 - (d - 1) - 1 = N - d - 1 := by omega
          have hb : d - 1 - 1 - j = d - 2 - j := by omega
          rw [ha, hb]
        have hFN2 : F (N - 2) (d - 1) = ∑ k ∈ Finset.range ((d - 1) + 1),
            (-1 : ℤ) ^ k * (Nat.choose (d - 1) k : ℤ) *
              (Nat.choose (N - d - 1) (d - 1 - k) : ℤ) := by
          simp only [F, hdN2, ↓reduceIte]
          apply Finset.sum_congr rfl
          intro k _
          have ha : N - 2 - (d - 1) = N - d - 1 := by omega
          rw [ha]
        rw [hBN, hBN1, hFN2]
        rw [Finset.sum_range_succ' (fun k => (-1 : ℤ) ^ k * (Nat.choose d k : ℤ) *
            (Nat.choose (N - d - 1) (d - 1 - k) : ℤ)) (d - 1)]
        rw [Finset.sum_range_succ' (fun k => (-1 : ℤ) ^ k * (Nat.choose (d - 1) k : ℤ) *
            (Nat.choose (N - d - 1) (d - 1 - k) : ℤ)) (d - 1)]
        have hsum :
            ∑ j ∈ Finset.range (d - 1),
              (-1 : ℤ) ^ (j + 1) * (Nat.choose d (j + 1) : ℤ) *
                (Nat.choose (N - d - 1) (d - 1 - (j + 1)) : ℤ) =
            -(∑ j ∈ Finset.range (d - 1),
              (-1 : ℤ) ^ j * (Nat.choose (d - 1) j : ℤ) *
                (Nat.choose (N - d - 1) (d - 2 - j) : ℤ)) +
            ∑ j ∈ Finset.range (d - 1),
              (-1 : ℤ) ^ (j + 1) * (Nat.choose (d - 1) (j + 1) : ℤ) *
                (Nat.choose (N - d - 1) (d - 1 - (j + 1)) : ℤ) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have hch : Nat.choose d (j + 1) = Nat.choose (d - 1) j + Nat.choose (d - 1) (j + 1) := by
            conv_lhs => rw [hd_eq]
            exact Nat.choose_succ_succ (d - 1) j
          have hsub : d - 1 - (j + 1) = d - 2 - j := by omega
          rw [hch, hsub, pow_succ]
          push_cast
          ring
        rw [hsum]
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
        ring

private lemma S_sub_S {N : ℕ} (hN : 1 ≤ N) :
    S N - S (N - 1) = ∑ d ∈ Finset.range (N + 1), B N d := by
  have hS1 : S (N - 1) = ∑ d ∈ Finset.range (N + 1), F (N - 1) d := by
    have hN1 : (N - 1) + 1 = N := by omega
    rw [S, hN1, Finset.sum_range_succ, F_gt (by omega), add_zero]
  rw [S, hS1, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  exact F_sub_F hN d

private lemma S_recurrence {N : ℕ} (hN : 2 ≤ N) : S N = 2 * S (N - 2) := by
  have h1 := S_sub_S (N := N) (by omega)
  have h2 := S_sub_S (N := N - 1) (by omega)
  have hB0 : B N 0 = 0 := by
    have hN0 : N ≠ 0 := by omega
    simp [B, hN0]
  have hsumB : ∑ d ∈ Finset.range (N + 1), B N d =
      -(∑ d ∈ Finset.range N, B (N - 1) d) + ∑ d ∈ Finset.range N, F (N - 2) d := by
    rw [Finset.sum_range_succ', hB0, add_zero]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    exact B_recurrence hN (Nat.succ_pos d)
  have hBN1 : ∑ d ∈ Finset.range N, B (N - 1) d = S (N - 1) - S (N - 2) := by
    have hN1 : (N - 1) + 1 = N := by omega
    have hN2 : (N - 1) - 1 = N - 2 := by omega
    rw [hN1, hN2] at h2
    exact h2.symm
  have hFN2 : ∑ d ∈ Finset.range N, F (N - 2) d = S (N - 2) := by
    have hN1 : N = (N - 2 + 1) + 1 := by omega
    have hgt : F (N - 2) (N - 2 + 1) = 0 := F_gt (by omega)
    calc ∑ d ∈ Finset.range N, F (N - 2) d
        = ∑ d ∈ Finset.range ((N - 2 + 1) + 1), F (N - 2) d := by conv_lhs => arg 1; rw [hN1]
      _ = ∑ d ∈ Finset.range (N - 2 + 1), F (N - 2) d + F (N - 2) (N - 2 + 1) :=
          Finset.sum_range_succ _ _
      _ = S (N - 2) := by rw [hgt, add_zero, S]
  rw [hsumB, hBN1, hFN2] at h1
  have h3 : S N = 2 * S (N - 2) := by
    have := congrArg (· + S (N - 1)) h1
    ring_nf at this ⊢
    exact this
  exact h3

private lemma S_eval (N : ℕ) :
    S N = if (N + 1) % 2 = 0 then 0 else (2 : ℤ) ^ (N / 2) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    match N with
    | 0 => simp [S, F]
    | 1 => simp [S, F, Finset.sum_range_succ]
    | N + 2 =>
      rw [S_recurrence (by omega)]
      have hsub : N + 2 - 2 = N := by omega
      rw [hsub, ih N (by omega)]
      have hmod : (N + 2 + 1) % 2 = (N + 1) % 2 := by omega
      rw [hmod]
      split_ifs with h
      · ring
      · have hdiv : (N + 2) / 2 = N / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        ring

private lemma trace_eq_S (N : ℕ) : (speziaMatrix (N + 1)).trace = S N := by
  simp only [Matrix.trace, Matrix.diag_apply, speziaMatrix, min_self, Nat.add_sub_cancel, S]
  rw [Fin.sum_univ_eq_sum_range (fun d =>
    ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (Nat.choose d k : ℤ) *
      (Nat.choose (N - d) (d - k) : ℤ))]
  apply Finset.sum_congr rfl
  intro d hd
  have hdN : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  simp only [F, hdN, ↓reduceIte]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [trace_eq_S, S_eval]
  simp
