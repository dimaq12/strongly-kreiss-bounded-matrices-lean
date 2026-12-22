import StrongKreissMatrices.AlternatingMultiplier
import StrongKreissMatrices.HilbertConstantOne
import StrongKreissMatrices.UnimodularTower

/-!
# Polynomial growth in the dimension on Hilbert spaces

The theorem of Lorist, Meyries and Veraar on strongly Kreiss bounded matrices, with a constant
arbitrarily close to `6`.  Matrices carry the Euclidean operator norm.
-/

namespace StrongKreissMatrices

open Finset Matrix
open scoped Matrix.Norms.L2Operator

/-- **Strong Kreiss constant close to one and powers of size `n ^ α`.**  For `0 < α < 1`, `n ≥ 1` and
`δ > 0` there is a `2n × 2n` matrix `T` with
`‖exp(z T)‖ ≤ (1 + (6 + δ) α / (1 - α)) e^{|z|}` for all `z`, with `‖T ^ N‖ ≥ ((n + 1) / 2) ^ α` for
some `N`, and with `T ^ (2 N) = 1`. -/
theorem hilbert_polynomial_growth {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (N : ℕ),
      ExpBound T (1 + (6 + δ) * (α / (1 - α))) ∧ (((n : ℝ) + 1) / 2) ^ α ≤ ‖T ^ N‖ ∧
        T ^ (2 * N) = 1 := by
  obtain ⟨ζ, N, hζ, hN, hV⟩ := exists_tower (2 * n) (half_pos hδ)
  have ha : 0 ≤ α / (1 - α) := div_nonneg h0.le (by linarith)
  refine ⟨blockCalc n α ζ, N, fun z => ?_, ?_, ?_⟩
  · have e : NormedSpace.exp (z • blockCalc n α ζ)
        = ((Real.exp ‖z‖ : ℝ) : ℂ) • blockCalc n α (fun k => dampedExp z (ζ k)) := by
      rw [blockCalc_smul, blockCalc_smul, exp_blockCalc]
      refine blockCalc_congr n α fun k _ => ?_
      rw [dampedExp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; ring
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    gcongr
    have hb := norm_blockCalc_le n h0 h1 (fun k => dampedExp z (ζ k)) zero_le_one
      (fun k _ => norm_dampedExp_le_one (hζ k))
    have hv : variation (fun k => dampedExp z (ζ k)) (2 * n - 1) ≤ 3 + δ / 2 := by
      have := hV z 0 (by omega)
      rw [← range_eq_Ico] at this
      have h2 := norm_nonneg (dampedExp z (ζ 0))
      rw [variation]
      linarith
    calc _ ≤ _ := hb
      _ ≤ 1 + 2 * (α / (1 - α)) * (3 + δ / 2) := by gcongr
      _ = _ := by ring
  · rw [blockCalc_pow, blockCalc_congr n α (fun k hk => hN k hk)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := le_norm_blockCalc_alternating m h0 h1
    push_cast
    rwa [show (m : ℝ) + 1 + 1 = m + 2 by ring]
  · rw [mul_comm, pow_mul, blockCalc_pow n α ζ N, blockCalc_congr n α (fun k hk => hN k hk),
      blockCalc_pow, ← blockCalc_one n α]
    refine blockCalc_congr n α fun k _ => ?_
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num

/-- **No dimension-free bound above the constant one.**  For every `K > 1` and `δ > 0` the exponent
`a = (K - 1) / (K + 5 + δ)` lies in `(0, 1)`, and in every even dimension `2n` some matrix with strong
Kreiss constant at most `K` has a power of norm at least `((n + 1) / 2) ^ a`. -/
theorem hilbert_growth_above_one {K : ℝ} (hK : 1 < K) {δ : ℝ} (hδ : 0 < δ) :
    0 < (K - 1) / (K + 5 + δ) ∧ (K - 1) / (K + 5 + δ) < 1 ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (N : ℕ), ExpBound T K ∧
        (((n : ℝ) + 1) / 2) ^ ((K - 1) / (K + 5 + δ)) ≤ ‖T ^ N‖ := by
  have hp : 0 < K + 5 + δ := by linarith
  have a0 : 0 < (K - 1) / (K + 5 + δ) := div_pos (by linarith) hp
  have a1 : (K - 1) / (K + 5 + δ) < 1 := by rw [div_lt_one hp]; linarith
  refine ⟨a0, a1, fun n hn => ?_⟩
  obtain ⟨T, N, h1, h2, -⟩ := hilbert_polynomial_growth a0 a1 hn hδ
  refine ⟨T, N, ?_, h2⟩
  convert h1 using 1
  have e : 1 - (K - 1) / (K + 5 + δ) = (6 + δ) / (K + 5 + δ) := by field_simp; ring
  have h6 : (6 + δ) ≠ 0 := by positivity
  rw [e]
  field_simp
  ring

/-- The contrast at the constant one: every power of a matrix with strong Kreiss constant at most `1`
has Euclidean operator norm at most `2`. -/
theorem matrix_norm_pow_le_two {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ}
    (h : ExpBound T 1) (m : ℕ) : ‖T ^ m‖ ≤ 2 := by
  have hc : Continuous (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have h' : ExpBound (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) T) 1 := fun z => by
    let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    let : NormedAlgebra ℚ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    rw [← map_smul, ← NormedSpace.map_exp _ hc]
    exact h z
  have := norm_pow_le_two_of_expBound_one h' m
  rw [← map_pow] at this
  exact this

end StrongKreissMatrices
