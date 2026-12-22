import StrongKreissMatrices.Variation
import StrongKreissMatrices.AlternatingMultiplier

/-!
# The blocks `A_n` of Lorist, Meyries and Veraar

`gen n α` is the `2n × 2n` matrix with eigenvalues `ev 0, …, ev (2n-1)` in the block basis and
`genInv n α` is its inverse.
-/

namespace StrongKreissMatrices

open Finset Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The block `A_n`. -/
noncomputable def gen (n : ℕ) (α : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  blockCalc n α ev

/-- The inverse of the block `A_n`. -/
noncomputable def genInv (n : ℕ) (α : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  blockCalc n α mu

theorem gen_mul_genInv (n : ℕ) (α : ℝ) : gen n α * genInv n α = 1 := by
  rw [gen, genInv, blockCalc_mul, ← blockCalc_one n α]
  exact blockCalc_congr n α fun k _ => ev_mul_mu k

theorem genInv_mul_gen (n : ℕ) (α : ℝ) : genInv n α * gen n α = 1 :=
  mul_eq_one_comm.1 (gen_mul_genInv n α)

theorem exp_smul_blockCalc (n : ℕ) (α : ℝ) (c : ℂ) (ξ : ℕ → ℂ) :
    NormedSpace.exp (c • blockCalc n α ξ) = blockCalc n α (fun k => Complex.exp (c * ξ k)) := by
  rw [blockCalc_smul, exp_blockCalc]

/-- **Semigroup bound** with `C₁ = 8 = 2 · 4`. -/
theorem norm_exp_gen_le (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • gen n α)‖
      ≤ (1 + 8 * (α / (1 - α))) * Real.exp (-(1 / (y (2 * n + 1) : ℝ) * t)) := by
  set ω : ℝ := 1 / (y (2 * n + 1) : ℝ) with hω
  have e : NormedSpace.exp ((t : ℂ) • gen n α)
      = ((Real.exp (-(ω * t)) : ℝ) : ℂ) • blockCalc n α (shiftedExp n t) := by
    rw [gen, exp_smul_blockCalc, blockCalc_smul]
    refine blockCalc_congr n α fun k _ => ?_
    rw [shiftedExp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [← hω]; push_cast; ring
  have hb := norm_blockCalc_le n h0 h1 (shiftedExp n t) zero_le_one
    (fun k hk => by rw [norm_shiftedExp]; exact modulus_le_one hk ht)
  have hv := variation_shiftedExp_le n ht
  have hρ : 0 < α / (1 - α) := div_pos h0 (by linarith)
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right (hb.trans ?_) (Real.exp_pos _).le
  nlinarith

theorem exp_pi_mu (k : ℕ) :
    Complex.exp ((Real.pi : ℂ) * mu k) = ((Real.exp (-Real.pi) : ℝ) : ℂ) * (-1) ^ y (k + 1) := by
  have : (Real.pi : ℂ) * mu k = ((-Real.pi : ℝ) : ℂ) + (y (k + 1) : ℂ) * (Real.pi * Complex.I) := by
    simp only [mu]; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.ofReal_exp]

theorem y_parity (j : ℕ) : Odd (y (2 * j)) ∧ Even (y (2 * j + 1)) := by
  induction j with
  | zero => exact ⟨by decide, by decide⟩
  | succ j ih =>
    have a : Odd (y (2 * j + 1 + 1)) := by
      simp only [y]; exact (ih.2.pow_of_ne_zero two_ne_zero).add_one
    refine ⟨a, ?_⟩
    have b : Even (y (2 * j + 1 + 1) ^ 2 + 1) := (a.pow).add_one
    exact b

/-- The exponential of the inverse block at time `π` is an alternating multiplier. -/
theorem exp_pi_genInv (n : ℕ) (α : ℝ) :
    NormedSpace.exp ((Real.pi : ℂ) • genInv n α)
      = ((Real.exp (-Real.pi) : ℝ) : ℂ) • blockCalc n α (fun k => (-1) ^ k) := by
  rw [genInv, exp_smul_blockCalc, blockCalc_smul]
  refine blockCalc_congr n α fun k _ => ?_
  rw [exp_pi_mu]
  congr 1
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [(y_parity j).2.neg_one_pow, (even_two_mul j).neg_one_pow]
  · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, (y_parity (j + 1)).1.neg_one_pow, (odd_two_mul_add_one j).neg_one_pow]

theorem le_norm_exp_pi_genInv {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Real.exp (-Real.pi) * (((n : ℝ) + 1) / 2) ^ α
      ≤ ‖NormedSpace.exp ((Real.pi : ℂ) • genInv n α)‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [exp_pi_genInv, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have := le_norm_blockCalc_alternating m h0 h1
  push_cast
  rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
  gcongr

end StrongKreissMatrices
