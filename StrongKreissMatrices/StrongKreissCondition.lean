import Mathlib

/-!
# The strong Kreiss condition: resolvent form and exponential form

Both conditions are formulated in a complex Banach algebra; the case of interest is the algebra of
bounded operators on a Banach space.  They are equivalent with the same constant.
-/

namespace StrongKreissMatrices

open Filter Topology MeasureTheory Set

section Definitions

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The strong Kreiss resolvent condition with constant `K`: every `z` with `|z| > 1` belongs to the
resolvent set, and `‖(z - a)^{-k}‖ ≤ K (|z| - 1)^{-k}` for all `k ≥ 1`. -/
def ResolventBound (a : A) (K : ℝ) : Prop :=
  ∀ z : ℂ, 1 < ‖z‖ → IsUnit (z • (1 : A) - a) ∧
    ∀ k : ℕ, 1 ≤ k → ‖Ring.inverse (z • (1 : A) - a) ^ k‖ ≤ K / (‖z‖ - 1) ^ k

/-- The exponential form of the strong Kreiss condition: `‖exp(z a)‖ ≤ K e^{|z|}` for all complex
`z`. -/
def ExpBound (a : A) (K : ℝ) : Prop :=
  ∀ z : ℂ, ‖NormedSpace.exp (z • a)‖ ≤ K * Real.exp ‖z‖

theorem ExpBound.mono {a : A} {K L : ℝ} (h : ExpBound a K) (hKL : K ≤ L) : ExpBound a L :=
  fun z => (h z).trans (by gcongr)

theorem ExpBound.norm_one_le {a : A} {K : ℝ} (h : ExpBound a K) : ‖(1 : A)‖ ≤ K := by
  simpa using h 0

/-- A unimodular multiple satisfies the condition with the same constant. -/
theorem ExpBound.smul {a : A} {K : ℝ} (h : ExpBound a K) {u : ℂ} (hu : ‖u‖ = 1) :
    ExpBound (u • a) K := fun z => by
  have := h (z * u)
  rwa [norm_mul, hu, mul_one, mul_smul] at this

end Definitions

section Laplace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The integrand of the Laplace transform of `t ↦ exp(t s)`. -/
noncomputable def laplaceKernel (s : A) (ρ t : ℝ) : A :=
  Real.exp (-ρ * t) • NormedSpace.exp (t • s)

/-- The Laplace transform of `t ↦ exp(t s)` at `ρ`. -/
noncomputable def laplace (s : A) (ρ : ℝ) : A := ∫ t in Ioi (0 : ℝ), laplaceKernel s ρ t

theorem hasDerivAt_laplaceKernel (s : A) (ρ t : ℝ) :
    HasDerivAt (laplaceKernel s ρ) (laplaceKernel s ρ t * (s - ρ • 1)) t := by
  have h1 : HasDerivAt (fun u : ℝ => Real.exp (-ρ * u)) (Real.exp (-ρ * t) * -ρ) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
  have h := h1.smul (hasDerivAt_exp_smul_const (𝕂 := ℝ) s t)
  have e : laplaceKernel s ρ t * (s - ρ • 1) = Real.exp (-ρ * t) • (NormedSpace.exp (t • s) * s)
      + (Real.exp (-ρ * t) * -ρ) • NormedSpace.exp (t • s) := by
    simp only [laplaceKernel, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one]
    module
  rw [e]
  exact h

omit [CompleteSpace A] in
theorem laplaceKernel_comm (s : A) (ρ t : ℝ) :
    laplaceKernel s ρ t * (s - ρ • 1) = (s - ρ • 1) * laplaceKernel s ρ t := by
  have h : Commute (NormedSpace.exp (t • s)) s :=
    ((Commute.refl s).smul_left t).exp_left
  have h' : Commute (laplaceKernel s ρ t) (s - ρ • 1) :=
    (h.smul_left _).sub_right ((Commute.one_right _).smul_right ρ)
  exact h'

theorem continuous_laplaceKernel (s : A) (ρ : ℝ) : Continuous (laplaceKernel s ρ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_laplaceKernel s ρ t).continuousAt

omit [CompleteSpace A] in
theorem norm_laplaceKernel_le {s : A} {K ρ : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • s)‖ ≤ K * Real.exp t) {t : ℝ} (ht : 0 ≤ t) :
    ‖laplaceKernel s ρ t‖ ≤ K * Real.exp ((1 - ρ) * t) := by
  rw [laplaceKernel, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (-ρ * t) * (K * Real.exp t) := by gcongr; exact h t ht
    _ = K * (Real.exp (-ρ * t) * Real.exp t) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem integrableOn_laplaceKernel {s : A} {K ρ : ℝ} (hρ : 1 < ρ)
    (h : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • s)‖ ≤ K * Real.exp t) :
    IntegrableOn (laplaceKernel s ρ) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (show 1 - ρ < 0 by linarith) 0).const_mul K)
    (continuous_laplaceKernel s ρ).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun t ht => norm_laplaceKernel_le h (le_of_lt ht))

omit [CompleteSpace A] in
theorem tendsto_laplaceKernel {s : A} {K ρ : ℝ} (hρ : 1 < ρ)
    (h : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • s)‖ ≤ K * Real.exp t) :
    Tendsto (laplaceKernel s ρ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => K * Real.exp ((1 - ρ) * t)) atTop (𝓝 (K * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show 1 - ρ < 0 by linarith))).const_mul K
  rw [mul_zero] at h0
  exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => norm_laplaceKernel_le h ht) h0

/-- The Laplace transform is the resolvent. -/
theorem laplace_mul {s : A} {K ρ : ℝ} (hρ : 1 < ρ)
    (h : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • s)‖ ≤ K * Real.exp t) :
    laplace s ρ * (ρ • 1 - s) = 1 ∧ (ρ • 1 - s) * laplace s ρ = 1 := by
  have hi := integrableOn_laplaceKernel hρ h
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun t _ => hasDerivAt_laplaceKernel s ρ t) (hi.mul_const _) (tendsto_laplaceKernel hρ h)
  have e0 : laplaceKernel s ρ 0 = 1 := by simp [laplaceKernel]
  rw [e0, zero_sub] at e
  have e' := e
  rw [integral_mul_const_of_integrable hi] at e
  simp only [laplaceKernel_comm] at e'
  rw [integral_const_mul_of_integrable hi] at e'
  constructor
  · rw [← neg_sub s, mul_neg, laplace, e, neg_neg]
  · rw [← neg_sub s, neg_mul, laplace, e', neg_neg]

/-- One resolvent step preserves an orbit bound; this replaces the derivative formula for the powers
of the resolvent. -/
theorem laplace_step {s : A} {K ρ : ℝ} (hρ : 1 < ρ)
    (h : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • s)‖ ≤ K * Real.exp t) {b : A} {c : ℝ}
    (hb : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • s) * b‖ ≤ c * Real.exp t) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • s) * (laplace s ρ * b)‖ ≤ c / (ρ - 1) * Real.exp t := by
  have hi := integrableOn_laplaceKernel hρ h
  have e : NormedSpace.exp (t • s) * (laplace s ρ * b)
      = ∫ u in Ioi (0 : ℝ), NormedSpace.exp (t • s) * (laplaceKernel s ρ u * b) := by
    rw [integral_const_mul_of_integrable (hi.mul_const _), integral_mul_const_of_integrable hi,
      laplace]
  have hneg : 1 - ρ < 0 := by linarith
  have bound : ∀ u ∈ Ioi (0 : ℝ), ‖NormedSpace.exp (t • s) * (laplaceKernel s ρ u * b)‖
      ≤ c * Real.exp t * Real.exp ((1 - ρ) * u) := by
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    have e1 : NormedSpace.exp (t • s) * (laplaceKernel s ρ u * b)
        = Real.exp (-ρ * u) • (NormedSpace.exp ((t + u) • s) * b) := by
      rw [add_smul, NormedSpace.exp_add_of_commute
        (((Commute.refl s).smul_left t).smul_right u), laplaceKernel]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ Real.exp (-ρ * u) * (c * Real.exp (t + u)) := by
          gcongr; exact hb _ (by positivity)
      _ = c * (Real.exp (-ρ * u) * Real.exp (t + u)) := by ring
      _ = c * (Real.exp t * Real.exp ((1 - ρ) * u)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = _ := by ring
  rw [e]
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi hneg 0).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall bound))).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi hneg]
  refine le_of_eq ?_
  have : ρ - 1 ≠ 0 := by linarith
  have h2 : 1 - ρ ≠ 0 := by linarith
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- Powers of the Laplace transform. -/
theorem norm_laplace_pow_le {s : A} {K ρ : ℝ} (hρ : 1 < ρ)
    (h : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • s)‖ ≤ K * Real.exp t) (k : ℕ) :
    ‖laplace s ρ ^ k‖ ≤ K / (ρ - 1) ^ k := by
  have key : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • s) * laplace s ρ ^ k‖ ≤ K / (ρ - 1) ^ k * Real.exp t := by
    intro k
    induction k with
    | zero => intro t ht; simpa using h t ht
    | succ k ih =>
      intro t ht
      have := laplace_step hρ h ih ht
      rwa [← pow_succ', div_div, ← pow_succ] at this
  simpa using key k 0 le_rfl

/-- **Exponential form implies resolvent form, with the same constant.** -/
theorem ExpBound.resolventBound {a : A} {K : ℝ} (h : ExpBound a K) : ResolventBound a K := by
  intro z hz
  set ρ := ‖z‖ with hρ
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ρ ≠ 0)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  set w : ℂ := z / ρ with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), ← hρ,
      div_self (by linarith)]
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hwn]; exact one_pos)
  set s : A := w⁻¹ • a with hs
  have hsb : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • s)‖ ≤ K * Real.exp t := by
    intro t ht
    have := (h.smul (u := w⁻¹) (by rw [norm_inv, hwn, inv_one])) (t : ℂ)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, Complex.coe_smul] at this
  have e : z • (1 : A) - a = w • ((ρ : ℝ) • (1 : A) - s) := by
    rw [smul_sub, hs, smul_smul, mul_inv_cancel₀ hw0, one_smul, ← Complex.coe_smul ρ (1 : A),
      smul_smul, hw, div_mul_cancel₀ _ hρ0]
  obtain ⟨l1, l2⟩ := laplace_mul hz hsb
  let U : Aˣ := ⟨z • (1 : A) - a, w⁻¹ • laplace s ρ, by
    rw [e, smul_mul_smul_comm, mul_inv_cancel₀ hw0, l2, one_smul], by
    rw [e, smul_mul_smul_comm, inv_mul_cancel₀ hw0, l1, one_smul]⟩
  have hU : Ring.inverse (z • (1 : A) - a) = w⁻¹ • laplace s ρ := Ring.inverse_unit U
  refine ⟨U.isUnit, fun k _ => ?_⟩
  rw [hU, smul_pow, norm_smul, norm_pow, norm_inv, hwn, inv_one, one_pow, one_mul]
  exact norm_laplace_pow_le hz hsb k

end Laplace

section Euler

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem norm_pow_sub_pow_le {x y : A} (hxy : Commute x y) {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (h1 : 1 ≤ M) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ n * M ^ n * ‖x - y‖ := by
  rw [← hxy.geom_sum₂_mul n]
  refine (norm_mul_le _ _).trans ?_
  gcongr
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _i ∈ Finset.range n, M ^ n := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hin := Finset.mem_range.1 hi
        calc _ ≤ ‖x‖ ^ i * ‖y‖ ^ (n - 1 - i) :=
              (norm_mul_le _ _).trans (by gcongr <;> exact norm_pow_le _ _)
          _ ≤ M ^ i * M ^ (n - 1 - i) := by gcongr
          _ = M ^ (n - 1) := by rw [← pow_add]; congr 1; omega
          _ ≤ M ^ n := pow_le_pow_right₀ h1 (by omega)
    _ = _ := by simp

omit [CompleteSpace A] in
theorem norm_exp_le_exp_norm (b : A) : ‖NormedSpace.exp b‖ ≤ Real.exp ‖b‖ := by
  have hs := NormedSpace.expSeries_div_hasSum_exp ‖b‖
  rw [← Real.exp_eq_exp_ℝ] at hs
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine tsum_of_norm_bounded hs fun m => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  gcongr
  exact norm_pow_le b m

/-- Euler's limit formula in a Banach algebra. -/
theorem tendsto_one_add_smul_pow (a : A) :
    Tendsto (fun n : ℕ => (1 + ((n : ℝ)⁻¹) • a) ^ n) atTop (𝓝 (NormedSpace.exp a)) := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • a) - (1 + t • a)) (a - a) 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) a 0
    have h2 : HasDerivAt (fun t : ℝ => 1 + t • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add 1
    have h3 := h1.sub h2
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h3
    exact h3
  rw [sub_self] at hd
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) *
      ‖NormedSpace.exp ((n : ℝ)⁻¹ • a) - (1 + (n : ℝ)⁻¹ • a)‖) atTop (𝓝 0) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
    have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      simpa using hn.ne'
    have := (hs.comp hn).norm
    simpa [Function.comp_def, norm_smul] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ n : ℕ, ‖(1 + ((n : ℝ)⁻¹) • a) ^ n - NormedSpace.exp a‖
      ≤ Real.exp ‖a‖ * ((n : ℝ) * ‖NormedSpace.exp ((n : ℝ)⁻¹ • a) - (1 + (n : ℝ)⁻¹ • a)‖) + 
        (if n = 0 then ‖(1 : A) - NormedSpace.exp a‖ else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [ite_eq_right hn.ne', add_zero]
    set b := (n : ℝ)⁻¹ • a with hbdef
    have e : NormedSpace.exp a = NormedSpace.exp b ^ n := by
      let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
      rw [← NormedSpace.exp_nsmul, hbdef, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hn'.ne', one_smul]
    have nb : ‖b‖ = ‖a‖ / n := by
      rw [hbdef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn']; ring
    have h1 : ‖1 + b‖ ≤ Real.exp ‖b‖ :=
      (norm_add_le _ _).trans (by rw [norm_one, add_comm]; exact Real.add_one_le_exp _)
    have h2 : ‖NormedSpace.exp b‖ ≤ Real.exp ‖b‖ := norm_exp_le_exp_norm b
    have hc : Commute (1 + b) (NormedSpace.exp b) :=
      (Commute.one_left _).add_left (Commute.refl b).exp_right
    rw [e]
    refine (norm_pow_sub_pow_le hc h1 h2 (Real.one_le_exp (norm_nonneg _)) n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, nb, mul_div_cancel₀ _ hn'.ne', norm_sub_rev]
    ring
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  have h2 : Tendsto (fun n : ℕ => if n = 0 then ‖(1 : A) - NormedSpace.exp a‖ else 0) atTop
      (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ite_eq_right hn.ne']
  simpa using (hlim.const_mul (Real.exp ‖a‖)).add h2

/-- **Resolvent form implies exponential form, with the same constant.** -/
theorem ResolventBound.expBound {a : A} {K : ℝ} (h : ResolventBound a K) : ExpBound a K := by
  have hK : 0 ≤ K := by
    have := ((norm_nonneg _).trans ((h 2 (by norm_num)).2 1 le_rfl))
    norm_num at this
    exact this
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · -- `‖1‖ ≤ K`, by letting `|z| → ∞` in the bound for the resolvent itself
    have hlim : Tendsto (fun n : ℕ => ‖(1 + ((n : ℝ)⁻¹) • (-a)) ^ 1‖ * (K * (1 - (n : ℝ)⁻¹)⁻¹))
        atTop (𝓝 (‖(1 + (0 : ℝ) • (-a)) ^ 1‖ * (K * (1 - 0)⁻¹))) := by
      have hn := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine Tendsto.mul ?_ (((tendsto_const_nhds.sub hn).inv₀ (by norm_num)).const_mul K)
      exact ((tendsto_const_nhds.add (hn.smul_const _)).pow 1).norm
    have hle : (1 : ℝ) ≤ ‖(1 + (0 : ℝ) • (-a)) ^ 1‖ * (K * (1 - 0)⁻¹) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_gt_atTop 1] with n hn
      have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
      obtain ⟨hu, hk⟩ := h (n : ℂ) (by simpa using hn1)
      have hk1 := hk 1 le_rfl
      have e : ((1 : A) + ((n : ℝ)⁻¹) • (-a)) ^ 1 * ((n : ℝ) • Ring.inverse ((n : ℂ) • (1 : A) - a))
          = 1 := by
        rw [pow_one, mul_smul_comm, ← smul_mul_assoc]
        have : (n : ℝ) • ((1 : A) + ((n : ℝ)⁻¹) • (-a)) = (n : ℂ) • (1 : A) - a := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ (by linarith), one_smul, ← sub_eq_add_neg,
            ← Complex.coe_smul]
          simp
        rw [this, Ring.mul_inverse_cancel _ hu]
      calc (1 : ℝ) = ‖((1 : A) + ((n : ℝ)⁻¹) • (-a)) ^ 1
            * ((n : ℝ) • Ring.inverse ((n : ℂ) • (1 : A) - a))‖ := by rw [e, norm_one]
        _ ≤ ‖((1 : A) + ((n : ℝ)⁻¹) • (-a)) ^ 1‖ * (n * (K / (n - 1))) := by
            refine (norm_mul_le _ _).trans ?_
            gcongr
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
            gcongr
            simpa using hk1
        _ = _ := by
            congr 1
            have : (n : ℝ) - 1 ≠ 0 := by linarith
            have h0 : (n : ℝ) ≠ 0 := by linarith
            have h3 : 1 - (n : ℝ)⁻¹ = (n - 1) / n := by field_simp
            rw [h3, inv_div]
            ring
    simpa using hle
  · have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hP : Tendsto (fun n : ℕ => ‖NormedSpace.exp (w • a) *
        (1 + ((n : ℝ)⁻¹) • (-(w • a))) ^ n‖ * (K * ((1 + (-‖w‖) / n) ^ n)⁻¹)) atTop
        (𝓝 (‖NormedSpace.exp (w • a) * NormedSpace.exp (-(w • a))‖
          * (K * (Real.exp (-‖w‖))⁻¹))) := by
      refine Tendsto.mul ((tendsto_one_add_smul_pow _).const_mul _).norm ?_
      exact ((Real.tendsto_one_add_div_pow_exp (-‖w‖)).inv₀ (Real.exp_pos _).ne').const_mul K
    have e1 : NormedSpace.exp (w • a) * NormedSpace.exp (-(w • a)) = 1 := by
      let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
      rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    rw [e1, norm_one, one_mul, ← Real.exp_neg, neg_neg] at hP
    refine ge_of_tendsto hP ?_
    obtain ⟨m, hm⟩ := exists_nat_gt ‖w‖
    filter_upwards [eventually_ge_atTop m] with n hn
    have hnw : ‖w‖ < n := hm.trans_le (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n := hwn.trans hnw
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hzn : ‖(n : ℂ) / w‖ = n / ‖w‖ := by simp
    obtain ⟨hu, hk⟩ := h ((n : ℂ) / w) (by rw [hzn, one_lt_div hwn]; exact hnw)
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < n := hn0
      exact_mod_cast this
    have hkn := hk n hn1
    set E := Ring.inverse (((n : ℂ) / w) • (1 : A) - a) with hE
    have hUE : ((n : ℂ) / w) • ((1 : A) + ((n : ℝ)⁻¹) • (-(w • a))) = ((n : ℂ) / w) • (1 : A) - a := by
      rw [smul_add, ← Complex.coe_smul, smul_neg, smul_neg, smul_smul, smul_smul, sub_eq_add_neg]
      congr 2
      have : (n : ℂ) / w * ((((n : ℝ)⁻¹ : ℝ) : ℂ) * w) = 1 := by
        push_cast; field_simp
      rw [mul_assoc, this, one_smul]
    have hinv : (1 + ((n : ℝ)⁻¹) • (-(w • a))) ^ n * (((n : ℂ) / w) ^ n • E ^ n) = 1 := by
      rw [mul_smul_comm, ← smul_mul_assoc, ← smul_pow, hUE, ← (Commute.mul_pow (?_ : Commute _ E)),
        hE, Ring.mul_inverse_cancel _ hu, one_pow]
      exact (Ring.mul_inverse_cancel _ hu).trans (Ring.inverse_mul_cancel _ hu).symm
    calc ‖NormedSpace.exp (w • a)‖ = ‖NormedSpace.exp (w • a) * (1 + ((n : ℝ)⁻¹) • (-(w • a))) ^ n
          * (((n : ℂ) / w) ^ n • E ^ n)‖ := by rw [mul_assoc, hinv, mul_one]
      _ ≤ ‖NormedSpace.exp (w • a) * (1 + ((n : ℝ)⁻¹) • (-(w • a))) ^ n‖
          * ((n / ‖w‖) ^ n * (K / (n / ‖w‖ - 1) ^ n)) := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          rw [norm_smul, norm_pow, hzn]
          rw [hzn] at hkn
          gcongr
      _ = _ := by
          congr 1
          have h3 : 1 + -‖w‖ / (n : ℝ) = (n / ‖w‖ - 1) / (n / ‖w‖) := by field_simp; ring
          rw [h3, div_pow ((n : ℝ) / ‖w‖ - 1), inv_div]
          ring

/-- **The two forms of the strong Kreiss condition are equivalent with the same constant.** -/
theorem resolventBound_iff_expBound {a : A} {K : ℝ} : ResolventBound a K ↔ ExpBound a K :=
  ⟨ResolventBound.expBound, ExpBound.resolventBound⟩

end Euler

end StrongKreissMatrices
