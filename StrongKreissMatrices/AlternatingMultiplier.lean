import StrongKreissMatrices.BlockCalculus

/-!
# The alternating multiplier of the block basis

The multiplier with eigenvalues `1, -1, 1, -1, …` has norm at least `((n + 1) / 2) ^ α`.
-/

namespace StrongKreissMatrices

open Finset Matrix
open scoped Matrix.Norms.L2Operator

theorem coef_growth {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (m : ℕ) :
    ((m : ℝ) + 1) * (((m : ℝ) + 2) / 2) ^ α ≤ coef (1 + (1 + α)) m := by
  induction m with
  | zero => simp [coef]
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hs := coef_succ (1 + (1 + α)) m
    have p1 : (0 : ℝ) < m + 1 := by positivity
    have p2 : (0 : ℝ) < m + 2 := by positivity
    have e : (((m : ℝ) + 3) / 2) = ((m : ℝ) + 2) / 2 * (1 + 1 / (m + 2)) := by field_simp; ring
    have bern := _root_.rpow_one_add_le_one_add_mul_self (s := 1 / ((m : ℝ) + 2)) (p := α)
      (by have : 0 < 1 / ((m : ℝ) + 2) := by positivity
          linarith) h0.le h1.le
    have hpow : (((m : ℝ) + 3) / 2) ^ α ≤ ((m + 2) / 2 : ℝ) ^ α * (1 + α * (1 / (m + 2))) := by
      rw [e, Real.mul_rpow (by positivity) (by positivity)]
      gcongr
    have hr : 0 ≤ ((m + 2) / 2 : ℝ) ^ α := by positivity
    push_cast
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring, show (m : ℝ) + 1 + 2 = m + 3 by ring]
    refine (mul_le_mul_of_nonneg_left hpow p2.le).trans ?_
    have e3 : ((m : ℝ) + 2) * (((m + 2) / 2 : ℝ) ^ α * (1 + α * (1 / (m + 2))))
        = (m + 2 + α) * ((m + 2) / 2 : ℝ) ^ α := by field_simp
    rw [e3]
    refine le_of_mul_le_mul_left ?_ p1
    rw [hs]
    have := mul_le_mul_of_nonneg_left ih (show 0 ≤ (m : ℝ) + 2 + α by linarith)
    calc _ = (m + 2 + α) * ((m + 1) * ((m + 2) / 2 : ℝ) ^ α) := by ring
      _ ≤ _ := this
      _ = _ := by ring

theorem sum_toep_entries (m : ℕ) (α : ℝ) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), toep (m + 1) α i j
      = ((coef (1 + (1 + α)) m : ℝ) : ℂ) := by
  have row : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), toep (m + 1) α i j
      = ((coef (1 + α) i : ℝ) : ℂ) := by
    intro i
    simp only [toep_apply]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => if j ≤ (i : ℕ) then ((coef α (i - j) : ℝ) : ℂ) else 0) (m + 1),
      ← sum_subset (show range ((i : ℕ) + 1) ⊆ range (m + 1) from
        range_subset_range.2 (by have := i.isLt; omega)), ← sum_coef,
      ← sum_range_reflect (coef α) ((i : ℕ) + 1), Complex.ofReal_sum]
    · refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [ite_eq_left (by omega), show (i : ℕ) + 1 - 1 - j = i - j by omega]
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (mem_range.2 (by omega)))]
  simp only [row]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((coef (1 + α) i : ℝ) : ℂ)) (m + 1), ← Complex.ofReal_sum,
    sum_coef]

/-- Testing the norm of a corner block with the constant vectors. -/
theorem corner_sum_le {m : ℕ} (Y Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    ‖∑ i, ∑ j, Y i j‖ ≤ ((m : ℝ) + 1) * ‖fromBlocks 0 Y Z 0‖ := by
  have h := norm_mulVec_sq_le (fromBlocks 0 Y Z 0) le_rfl
    (Sum.elim (fun _ : Fin (m + 1) => (0 : ℂ)) (fun _ : Fin (m + 1) => (1 : ℂ)))
  rw [fromBlocks_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
    add_zero, zero_add] at h
  have e : ∀ i, (Y *ᵥ fun _ => (1 : ℂ)) i = ∑ j, Y i j := fun i => by
    simp [Matrix.mulVec, dotProduct]
  simp only [e] at h
  have c : ∑ x : Fin (m + 1), ‖(1 : ℂ)‖ ^ 2 = (m : ℝ) + 1 := by simp
  have c0 : ∑ x : Fin (m + 1), ‖(0 : ℂ)‖ ^ 2 = 0 := by simp
  rw [c, c0, zero_add] at h
  have p : 0 ≤ ∑ i, ‖(Z *ᵥ fun _ : Fin (m + 1) => (0 : ℂ)) i‖ ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  have cs : (∑ i, ‖∑ j, Y i j‖) ^ 2 ≤ ((m : ℝ) + 1) * ∑ i, ‖∑ j, Y i j‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (m + 1))))
      (f := fun i => ‖∑ j, Y i j‖)
    simpa using this
  have t : ‖∑ i, ∑ j, Y i j‖ ≤ ∑ i, ‖∑ j, Y i j‖ := norm_sum_le _ _
  refine t.trans (le_of_sq_le_sq ?_ (by positivity))
  calc _ ≤ ((m : ℝ) + 1) * ∑ i, ‖∑ j, Y i j‖ ^ 2 := cs
    _ ≤ ((m : ℝ) + 1) * (‖fromBlocks 0 Y Z 0‖ ^ 2 * (m + 1)) := by
        gcongr
        linarith
    _ = _ := by ring

theorem blockCalc_alternating (n : ℕ) (α : ℝ) :
    blockCalc n α (fun k => (-1) ^ k) = fromBlocks 0 (toep n α) (toep n (-α)) 0 := by
  have ev1 : ∀ j : ℕ, ((-1 : ℂ)) ^ (2 * j) = 1 := fun j => (even_two_mul j).neg_one_pow
  have od1 : ∀ j : ℕ, ((-1 : ℂ)) ^ (2 * j + 1) = -1 := fun j => (odd_two_mul_add_one j).neg_one_pow
  rw [blockCalc_eq_fromBlocks]
  simp only [ev1, od1]
  norm_num
  rw [toep_mul, toep_mul, add_halves, ← neg_add, add_halves]
  exact ⟨rfl, rfl⟩

theorem le_norm_blockCalc_alternating (m : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (((m : ℝ) + 2) / 2) ^ α ≤ ‖blockCalc (m + 1) α (fun k => (-1) ^ k)‖ := by
  rw [blockCalc_alternating]
  have h := corner_sum_le (toep (m + 1) α) (toep (m + 1) (-α))
  rw [sum_toep_entries, Complex.norm_real, Real.norm_eq_abs] at h
  have g := coef_growth h0 h1 m
  have p : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact le_of_mul_le_mul_left (g.trans ((le_abs_self _).trans h)) p

theorem blockCalc_pow (n : ℕ) (α : ℝ) (ξ : ℕ → ℂ) (N : ℕ) :
    blockCalc n α ξ ^ N = blockCalc n α (fun k => ξ k ^ N) := by
  induction N with
  | zero => simp only [pow_zero]; exact (blockCalc_one n α).symm
  | succ N ih => rw [pow_succ, ih, blockCalc_mul]; simp only [pow_succ]

end StrongKreissMatrices
