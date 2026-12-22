import StrongKreissMatrices.InverseBlocks
import StrongKreissMatrices.StrongKreissCondition

/-!
# Cayley transforms of the blocks

For every step size `h > 0` there are `2n × 2n` matrices with uniformly bounded semigroup whose
Cayley transforms are uniformly Kreiss bounded, while their strong Kreiss constants are at least of
size `n ^ α`.
-/

namespace StrongKreissMatrices

open Finset Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The Kreiss resolvent condition with constant `K`. -/
def KreissBound {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a : A) (K : ℝ) : Prop :=
  ∀ z : ℂ, 1 < ‖z‖ → IsUnit (z • (1 : A) - a) ∧
    ‖Ring.inverse (z • (1 : A) - a)‖ ≤ K / (‖z‖ - 1)

theorem ResolventBound.kreissBound {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {a : A} {K : ℝ}
    (h : ResolventBound a K) : KreissBound a K :=
  fun z hz => ⟨(h z hz).1, by simpa using (h z hz).2 1 le_rfl⟩

/-- Power boundedness implies the strong Kreiss condition with the same constant. -/
theorem expBound_of_norm_pow_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {a : A} {K : ℝ} (h : ∀ m : ℕ, ‖a ^ m‖ ≤ K) : ExpBound a K := by
  intro z
  have hs := NormedSpace.expSeries_div_hasSum_exp ‖z‖
  rw [← Real.exp_eq_exp_ℝ] at hs
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine tsum_of_norm_bounded (hs.mul_left K) fun m => ?_
  rw [smul_pow, norm_smul, norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
  calc _ ≤ ((m.factorial : ℝ))⁻¹ * (‖z‖ ^ m * K) := by gcongr; exact h m
    _ = _ := by ring

/-- The eigenvalues of the Cayley transform. -/
noncomputable def cayEv (κ : ℝ) (k : ℕ) : ℂ := (mu k + κ) / (mu k - κ)

theorem mu_sub_ne_zero {κ : ℝ} (hκ : 0 < κ) (k : ℕ) : mu k - κ ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [Complex.sub_re, mu_re, Complex.ofReal_re, Complex.zero_re] at this
  linarith

theorem norm_cayEv_le {κ : ℝ} (hκ : 0 < κ) (k : ℕ) : ‖cayEv κ k‖ ≤ 1 := by
  rw [cayEv, norm_div, div_le_one (norm_pos_iff.2 (mu_sub_ne_zero hκ k))]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, mu_re,
    Complex.ofReal_re, Complex.ofReal_im]
  nlinarith

/-- A chord of a circle is at most the arc, in the form needed for resolvents. -/
theorem chord_le_arctan {s t : ℝ} (hst : s ≤ t) :
    (t - s) / (√(1 + s ^ 2) * √(1 + t ^ 2)) ≤ Real.arctan t - Real.arctan s := by
  have h0 : 0 ≤ Real.arctan t - Real.arctan s := sub_nonneg.2 (Real.arctan_strictMono.monotone hst)
  refine le_trans (le_of_eq ?_) (Real.sin_le h0)
  rw [Real.sin_sub, Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan]
  have a : √(1 + s ^ 2) ≠ 0 := by positivity
  have b : √(1 + t ^ 2) ≠ 0 := by positivity
  field_simp

theorem norm_inv_sub_inv_le {V a b : ℝ} (hV : 0 < V) (hab : a ≤ b) :
    ‖((-V : ℂ) + a * Complex.I)⁻¹ - ((-V : ℂ) + b * Complex.I)⁻¹‖
      ≤ (Real.arctan (b / V) - Real.arctan (a / V)) / V := by
  have nrm : ∀ x : ℝ, ‖(-V : ℂ) + x * Complex.I‖ = V * √(1 + (x / V) ^ 2) := by
    intro x
    rw [show (-V : ℂ) = ((-V : ℝ) : ℂ) by push_cast; rfl, Complex.norm_add_mul_I]
    rw [show (-V) ^ 2 + x ^ 2 = V ^ 2 * (1 + (x / V) ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg V), Real.sqrt_sq hV.le]
  have nz : ∀ x : ℝ, (-V : ℂ) + x * Complex.I ≠ 0 := fun x => by
    rw [← norm_pos_iff, nrm]; positivity
  have h := chord_le_arctan (div_le_div_of_nonneg_right hab hV.le)
  rw [inv_sub_inv (nz a) (nz b), norm_div, norm_mul, nrm, nrm]
  have e : ‖(-V : ℂ) + b * Complex.I - (-V + a * Complex.I)‖ = b - a := by
    rw [show (-V : ℂ) + b * Complex.I - (-V + a * Complex.I) = ((b - a : ℝ) : ℂ) * Complex.I by
      push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  rw [e, le_div_iff₀ hV]
  refine le_trans (le_of_eq ?_) h
  have p1 : √(1 + (a / V) ^ 2) ≠ 0 := by positivity
  have p2 : √(1 + (b / V) ^ 2) ≠ 0 := by positivity
  field_simp

/-- The normalised resolvent symbols of the Cayley transform have variation at most `π`. -/
theorem variation_resolvent_le {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : 1 < ‖z‖) (m : ℕ) :
    variation (fun k => ((‖z‖ - 1 : ℝ) : ℂ) * (z - cayEv κ k)⁻¹) m ≤ Real.pi := by
  have hz1 : z - 1 ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, norm_one] at hz; exact lt_irrefl _ hz
  have hρ : 0 < ‖z‖ - 1 := by linarith
  set w : ℂ := κ * (z + 1) / (z - 1) with hw
  set S : ℝ := ‖z - 1‖ ^ 2 with hS
  have hS0 : 0 < S := by have := norm_pos_iff.2 hz1; positivity
  have hwre : w.re = κ * (‖z‖ ^ 2 - 1) / S := by
    rw [hw, mul_div_assoc, Complex.re_ofReal_mul, mul_div_assoc]
    congr 1
    rw [Complex.div_re, hS, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← add_div]
    congr 1
    rw [Complex.normSq_apply]
    simp
    ring
  set V : ℝ := 1 + w.re with hV
  have hwpos : 0 < w.re := by rw [hwre]; exact div_pos (mul_pos hκ (by nlinarith)) hS0
  have hV0 : 0 < V := by linarith
  have muw : ∀ k, mu k - w = (-V : ℂ) + ((y (k + 1) - w.im : ℝ) : ℂ) * Complex.I := by
    intro k
    apply Complex.ext
    · simp [mu_re, hV]; ring
    · simp [mu_im, hV]
  have muw0 : ∀ k, mu k - w ≠ 0 := fun k h => by
    have := congrArg Complex.re h
    rw [Complex.sub_re, mu_re, Complex.zero_re] at this
    linarith
  have form : ∀ k, (z - cayEv κ k)⁻¹ = (z - 1)⁻¹ + 2 * κ / (z - 1) ^ 2 * (mu k - w)⁻¹ := by
    intro k
    have a := mu_sub_ne_zero hκ k
    have b := muw0 k
    have c : (z - 1) * mu k - κ * (z + 1) ≠ 0 := by
      have : (z - 1) * mu k - κ * (z + 1) = (z - 1) * (mu k - w) := by rw [hw]; field_simp
      rw [this]; exact mul_ne_zero hz1 b
    have d : z - cayEv κ k = ((z - 1) * mu k - κ * (z + 1)) / (mu k - κ) := by
      rw [cayEv]; field_simp; ring
    have e : mu k - w = ((z - 1) * mu k - κ * (z + 1)) / (z - 1) := by rw [hw]; field_simp
    have g : mu k - κ = (((z - 1) * mu k - κ * (z + 1)) + 2 * κ) / (z - 1) := by
      rw [eq_div_iff hz1]; ring
    rw [d, e, inv_div, inv_div, g]
    generalize (z - 1) * mu k - κ * (z + 1) = D at c ⊢
    generalize z - 1 = u at hz1 ⊢
    field_simp
  have coef0 : ‖((‖z‖ - 1 : ℝ) : ℂ) * (2 * κ / (z - 1) ^ 2)‖ = (‖z‖ - 1) * (2 * κ / S) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, norm_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ, Complex.norm_ofNat, hS]
  have step : ∀ k, ‖((‖z‖ - 1 : ℝ) : ℂ) * (z - cayEv κ k)⁻¹
      - ((‖z‖ - 1 : ℝ) : ℂ) * (z - cayEv κ (k + 1))⁻¹‖
      ≤ (‖z‖ - 1) * (2 * κ / S) / V * (Real.arctan ((y (k + 1 + 1) - w.im) / V)
        - Real.arctan ((y (k + 1) - w.im) / V)) := by
    intro k
    have e : ((‖z‖ - 1 : ℝ) : ℂ) * (z - cayEv κ k)⁻¹ - ((‖z‖ - 1 : ℝ) : ℂ) * (z - cayEv κ (k + 1))⁻¹
        = ((‖z‖ - 1 : ℝ) : ℂ) * (2 * κ / (z - 1) ^ 2) * ((mu k - w)⁻¹ - (mu (k + 1) - w)⁻¹) := by
      rw [form, form]; ring
    rw [e, norm_mul, coef0, muw, muw]
    have := norm_inv_sub_inv_le hV0
      (show (y (k + 1) : ℝ) - w.im ≤ y (k + 1 + 1) - w.im by linarith [y_le_succ (k + 1)])
    calc _ ≤ (‖z‖ - 1) * (2 * κ / S) * ((Real.arctan ((y (k + 1 + 1) - w.im) / V)
          - Real.arctan ((y (k + 1) - w.im) / V)) / V) := by gcongr
      _ = _ := by ring
  have cst : (‖z‖ - 1) * (2 * κ / S) / V ≤ 1 := by
    rw [div_le_one hV0]
    have h1 : (‖z‖ - 1) * (2 * κ / S) ≤ w.re := by
      rw [hwre, mul_div_assoc', div_le_div_iff_of_pos_right hS0]
      nlinarith [mul_pos hκ hρ]
    linarith
  have hc0 : 0 ≤ (‖z‖ - 1) * (2 * κ / S) / V := by positivity
  calc _ ≤ ∑ k ∈ range m, (‖z‖ - 1) * (2 * κ / S) / V
        * (Real.arctan ((y (k + 1 + 1) - w.im) / V) - Real.arctan ((y (k + 1) - w.im) / V)) :=
        sum_le_sum fun k _ => step k
    _ = (‖z‖ - 1) * (2 * κ / S) / V * (Real.arctan ((y (m + 1) - w.im) / V)
        - Real.arctan ((y (0 + 1) - w.im) / V)) := by
        rw [← mul_sum, Finset.sum_range_sub (fun k => Real.arctan ((y (k + 1) - w.im) / V))]
    _ ≤ 1 * Real.pi := by
        have a := Real.arctan_lt_pi_div_two ((y (m + 1) - w.im) / V)
        have b := Real.neg_pi_div_two_lt_arctan ((y (0 + 1) - w.im) / V)
        have c : Real.arctan ((y (0 + 1) - w.im) / V) ≤ Real.arctan ((y (m + 1) - w.im) / V) := by
          apply Real.arctan_strictMono.monotone
          have := y_mono (show 0 + 1 ≤ m + 1 by omega)
          gcongr
        refine mul_le_mul cst (by linarith) (by linarith) zero_le_one
    _ = _ := one_mul _

/-- The matrix with the eigenvalues of the Cayley transform in the block basis. -/
noncomputable def cayleyBlock (n : ℕ) (α κ : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  blockCalc n α (cayEv κ)

theorem blockCalc_const (n : ℕ) (α : ℝ) (c : ℂ) :
    blockCalc n α (fun _ => c) = c • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) := by
  rw [← blockCalc_one n α, blockCalc_smul]; simp

/-- `cayleyBlock n α κ` is the Cayley transform `(1 + κ A)(1 - κ A)⁻¹` of `A = gen n α`. -/
theorem cayleyBlock_isCayley (n : ℕ) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    IsUnit (1 - (κ : ℂ) • gen n α) ∧
      cayleyBlock n α κ * (1 - (κ : ℂ) • gen n α) = 1 + (κ : ℂ) • gen n α := by
  have e1 : 1 - (κ : ℂ) • gen n α = blockCalc n α (fun k => 1 - κ * ev k) := by
    rw [gen, sub_eq_add_neg, ← neg_smul, blockCalc_smul, ← blockCalc_one n α, blockCalc_add]
    exact blockCalc_congr n α fun k _ => by ring
  have e2 : 1 + (κ : ℂ) • gen n α = blockCalc n α (fun k => 1 + κ * ev k) := by
    rw [gen, blockCalc_smul, ← blockCalc_one n α, blockCalc_add]
  have f : ∀ k, 1 - κ * ev k = (mu k - κ) / mu k := fun k => by
    have := mu_ne_zero k
    rw [ev]; field_simp
  have m1 : blockCalc n α (fun k => 1 - κ * ev k) * blockCalc n α (fun k => (1 - κ * ev k)⁻¹)
      = 1 := by
    rw [blockCalc_mul, ← blockCalc_one n α]
    refine blockCalc_congr n α fun k _ => mul_inv_cancel₀ ?_
    rw [f]; exact div_ne_zero (mu_sub_ne_zero hκ k) (mu_ne_zero k)
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact IsUnit.of_mul_eq_one _ m1
  · rw [e1, e2, cayleyBlock, blockCalc_mul]
    refine blockCalc_congr n α fun k _ => ?_
    have a := mu_sub_ne_zero hκ k
    have b := mu_ne_zero k
    rw [f, cayEv, ev]
    field_simp

theorem sub_cayEv_ne_zero {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : 1 < ‖z‖) (k : ℕ) :
    z - cayEv κ k ≠ 0 := fun h => by
  have := norm_cayEv_le hκ k
  rw [← sub_eq_zero.1 h] at this
  linarith

theorem resolvent_cayleyBlock (n : ℕ) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) {z : ℂ} (hz : 1 < ‖z‖) :
    IsUnit (z • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - cayleyBlock n α κ) ∧
      Ring.inverse (z • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - cayleyBlock n α κ)
        = blockCalc n α (fun k => (z - cayEv κ k)⁻¹) := by
  have e : z • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - cayleyBlock n α κ
      = blockCalc n α (fun k => z - cayEv κ k) := by
    rw [← blockCalc_const n α z, cayleyBlock, sub_eq_add_neg, ← neg_one_smul ℂ, blockCalc_smul,
      blockCalc_add]
    exact blockCalc_congr n α fun k _ => by ring
  have m1 : blockCalc n α (fun k => z - cayEv κ k) * blockCalc n α (fun k => (z - cayEv κ k)⁻¹)
      = 1 := by
    rw [blockCalc_mul, ← blockCalc_one n α]
    exact blockCalc_congr n α fun k _ => mul_inv_cancel₀ (sub_cayEv_ne_zero hκ hz k)
  have m2 : blockCalc n α (fun k => (z - cayEv κ k)⁻¹) * blockCalc n α (fun k => z - cayEv κ k)
      = 1 := mul_eq_one_comm.1 m1
  rw [e]
  exact ⟨⟨⟨_, _, m1, m2⟩, rfl⟩, Ring.inverse_unit ⟨_, _, m1, m2⟩⟩

/-- **The Cayley transforms are uniformly Kreiss bounded.** -/
theorem cayleyBlock_kreissBound (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {κ : ℝ} (hκ : 0 < κ) :
    KreissBound (cayleyBlock n α κ) (1 + 2 * Real.pi * (α / (1 - α))) := by
  intro z hz
  obtain ⟨hu, hi⟩ := resolvent_cayleyBlock n α hκ hz
  refine ⟨hu, ?_⟩
  have hρ : 0 < ‖z‖ - 1 := by linarith
  have ha : 0 ≤ α / (1 - α) := div_nonneg h0.le (by linarith)
  rw [hi, le_div_iff₀ hρ]
  have e : ‖blockCalc n α (fun k => (z - cayEv κ k)⁻¹)‖ * (‖z‖ - 1)
      = ‖blockCalc n α (fun k => ((‖z‖ - 1 : ℝ) : ℂ) * (z - cayEv κ k)⁻¹)‖ := by
    rw [← blockCalc_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, mul_comm]
  rw [e]
  have hb := norm_blockCalc_le n h0 h1 (fun k => ((‖z‖ - 1 : ℝ) : ℂ) * (z - cayEv κ k)⁻¹)
    zero_le_one (fun k _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, norm_inv]
      have h2 : ‖z‖ - 1 ≤ ‖z - cayEv κ k‖ := by
        linarith [norm_sub_norm_le z (cayEv κ k), norm_cayEv_le hκ k]
      rw [← div_eq_mul_inv, div_le_one (hρ.trans_le h2)]
      exact h2)
  calc _ ≤ _ := hb
    _ ≤ 1 + 2 * (α / (1 - α)) * Real.pi := by
        gcongr; exact variation_resolvent_le hκ hz _
    _ = _ := by ring

/-- The resolvent powers at `z = -3` converge to the exponential of the inverse block. -/
theorem tendsto_resolvent_symbol (k : ℕ) :
    Tendsto (fun N : ℕ => ((-2 : ℂ) * (-3 - cayEv ((N : ℝ) / Real.pi) k)⁻¹) ^ N) atTop
      (𝓝 (Complex.exp (Real.pi * mu k))) := by
  have hpi := Real.pi_pos
  have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have den : ∀ N : ℕ, (N : ℂ) - 2 * Real.pi * mu k ≠ 0 := by
    intro N hz
    have := congrArg Complex.re hz
    have hr : ((N : ℂ) - 2 * Real.pi * mu k).re = N + 2 * Real.pi := by
      rw [Complex.sub_re, Complex.natCast_re, show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by
        push_cast; rfl, Complex.re_ofReal_mul, mu_re]
      ring
    rw [hr, Complex.zero_re] at this
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  let g : ℕ → ℂ := fun N => Real.pi * mu k / ((N : ℂ) - 2 * Real.pi * mu k)
  have lim : Tendsto (fun N : ℕ => (N : ℂ) * g N) atTop (𝓝 (Real.pi * mu k)) := by
    have inv0 : Tendsto (fun N : ℕ => ((N : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have l1 : Tendsto (fun N : ℕ => (1 : ℂ) - 2 * Real.pi * mu k * (N : ℂ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (inv0.const_mul (2 * Real.pi * mu k))
    have l := (tendsto_const_nhds (x := (Real.pi : ℂ) * mu k)).div l1 one_ne_zero
    rw [div_one] at l
    refine l.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have d := den N
    have d2 : 1 - 2 * Real.pi * mu k * (N : ℂ)⁻¹ = ((N : ℂ) - 2 * Real.pi * mu k) / N := by
      field_simp
    simp only [g, Pi.div_apply]
    rw [d2]
    field_simp
  refine (Complex.tendsto_one_add_pow_exp_of_tendsto lim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  congr 1
  have hκ : 0 < (N : ℝ) / Real.pi := div_pos (by exact_mod_cast hN) hpi
  have hne := mu_sub_ne_zero hκ k
  have d := den N
  have e : (-3 : ℂ) - cayEv ((N : ℝ) / Real.pi) k
      = 2 * ((N : ℂ) - 2 * Real.pi * mu k) / (Real.pi * (mu k - (((N : ℝ) / Real.pi : ℝ) : ℂ))) := by
    rw [cayEv, eq_div_iff (mul_ne_zero hpic hne)]
    have : (-3 - (mu k + (((N : ℝ) / Real.pi : ℝ) : ℂ)) / (mu k - (((N : ℝ) / Real.pi : ℝ) : ℂ)))
        * (Real.pi * (mu k - (((N : ℝ) / Real.pi : ℝ) : ℂ)))
        = Real.pi * (-3 * (mu k - (((N : ℝ) / Real.pi : ℝ) : ℂ))
          - (mu k + (((N : ℝ) / Real.pi : ℝ) : ℂ))) := by
      field_simp
    rw [this]
    push_cast
    field_simp
    ring
  have hk : (Real.pi : ℂ) * (mu k - (((N : ℝ) / Real.pi : ℝ) : ℂ)) = Real.pi * mu k - N := by
    push_cast; field_simp
  rw [e, inv_div, hk]
  simp only [g]
  rw [one_add_div d, mul_div_assoc', div_eq_div_iff d (mul_ne_zero two_ne_zero d)]
  ring

theorem tendsto_blockCalc (n : ℕ) (α : ℝ) {F : ℕ → ℕ → ℂ} {ξ : ℕ → ℂ}
    (h : ∀ k, Tendsto (fun N => F N k) atTop (𝓝 (ξ k))) :
    Tendsto (fun N => blockCalc n α (F N)) atTop (𝓝 (blockCalc n α ξ)) := by
  simp only [blockCalc_eq_sum]
  exact tendsto_finsetSum _ fun k _ => (h k).smul_const _

/-- **Kreiss bounded Cayley transforms with large strong Kreiss constant.**  For `0 < α < 1`, `n ≥ 1`
and every step size `h > 0` there are `2n × 2n` matrices `A` and `C` such that the semigroup of `A`
is bounded by `1 + 8 α / (1 - α)`, `C = (1 + (h/2) A)(1 - (h/2) A)⁻¹` is Kreiss bounded with constant
`1 + 2 π α / (1 - α)`, and every constant in the strong Kreiss condition for `C`, and hence every
bound for its powers, is at least `(e^{-π} / 2) ((n + 1) / 2) ^ α`. -/
theorem cayley_strong_kreiss_growth {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {n : ℕ} (hn : 1 ≤ n) {h : ℝ}
    (hh : 0 < h) :
    ∃ A C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ, IsUnit A ∧
      (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ 1 + 8 * (α / (1 - α))) ∧
      IsUnit (1 - ((h / 2 : ℝ) : ℂ) • A) ∧
      C * (1 - ((h / 2 : ℝ) : ℂ) • A) = 1 + ((h / 2 : ℝ) : ℂ) • A ∧
      KreissBound C (1 + 2 * Real.pi * (α / (1 - α))) ∧
      (∀ K, ResolventBound C K → Real.exp (-Real.pi) / 2 * (((n : ℝ) + 1) / 2) ^ α ≤ K) ∧
      ∀ K, (∀ m : ℕ, ‖C ^ m‖ ≤ K) → Real.exp (-Real.pi) / 2 * (((n : ℝ) + 1) / 2) ^ α ≤ K := by
  have hpi := Real.pi_pos
  have ha : 0 ≤ α / (1 - α) := div_nonneg h0.le (by linarith)
  have hlow := le_norm_exp_pi_genInv hn h0 h1
  set L := (((n : ℝ) + 1) / 2) ^ α with hL
  have hL0 : 0 < L := by positivity
  have hlim : Tendsto (fun N : ℕ => ‖blockCalc n α (fun k =>
      ((-2 : ℂ) * (-3 - cayEv ((N : ℝ) / Real.pi) k)⁻¹) ^ N)‖) atTop
      (𝓝 ‖NormedSpace.exp ((Real.pi : ℂ) • genInv n α)‖) := by
    rw [genInv, exp_smul_blockCalc]
    exact (tendsto_blockCalc n α fun k => tendsto_resolvent_symbol k).norm
  have hlt : Real.exp (-Real.pi) / 2 * L < ‖NormedSpace.exp ((Real.pi : ℂ) • genInv n α)‖ := by
    have := mul_pos (Real.exp_pos (-Real.pi)) hL0
    linarith
  obtain ⟨N, hN, hN1⟩ := ((hlim.eventually (eventually_gt_nhds hlt)).and
    (eventually_ge_atTop 1)).exists
  set κ : ℝ := (N : ℝ) / Real.pi with hκd
  have hκ : 0 < κ := div_pos (by exact_mod_cast hN1) hpi
  set q : ℝ := 2 * κ / h with hq
  have hq0 : 0 < q := by positivity
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hscale : ((h / 2 : ℝ) : ℂ) • ((q : ℂ) • gen n α) = (κ : ℂ) • gen n α := by
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    rw [hq]; field_simp
  have strong : ∀ K, ResolventBound (cayleyBlock n α κ) K → Real.exp (-Real.pi) / 2 * L ≤ K := by
    intro K hK
    have h3 : (1 : ℝ) < ‖(-3 : ℂ)‖ := by norm_num
    have hk := (hK (-3) h3).2 N hN1
    rw [(resolvent_cayleyBlock n α hκ h3).2, blockCalc_pow] at hk
    have n3 : ‖(-3 : ℂ)‖ - 1 = 2 := by norm_num
    rw [n3, le_div_iff₀ (by positivity)] at hk
    have e : blockCalc n α (fun k => ((-2 : ℂ) * (-3 - cayEv κ k)⁻¹) ^ N)
        = ((-2 : ℂ) ^ N) • blockCalc n α (fun k => ((-3 - cayEv κ k)⁻¹) ^ N) := by
      rw [blockCalc_smul]; simp only [mul_pow]
    rw [e, norm_smul, norm_pow, norm_neg, Complex.norm_ofNat, mul_comm] at hN
    linarith
  refine ⟨(q : ℂ) • gen n α, cayleyBlock n α κ, ?_, fun t ht => ?_, ?_, ?_,
    cayleyBlock_kreissBound n h0 h1 hκ, strong, fun K hK => ?_⟩
  · refine IsUnit.of_mul_eq_one ((q : ℂ)⁻¹ • genInv n α) ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hqc, gen_mul_genInv, one_smul]
  · rw [smul_smul, ← Complex.ofReal_mul]
    refine (norm_exp_gen_le n h0 h1 (mul_nonneg ht hq0.le)).trans ?_
    have hy := y_pos (2 * n + 1)
    have : Real.exp (-(1 / (y (2 * n + 1) : ℝ) * (t * q))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    exact mul_le_of_le_one_right (by positivity) this
  · rw [hscale]; exact (cayleyBlock_isCayley n α hκ).1
  · rw [hscale]; exact (cayleyBlock_isCayley n α hκ).2
  · exact strong K (expBound_of_norm_pow_le hK).resolventBound

end StrongKreissMatrices
