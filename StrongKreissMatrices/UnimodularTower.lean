import Mathlib

/-!
# Exponentials along rapidly converging unimodular sequences

For a unimodular sequence `ζ 0, ζ 1, …` tending to `1` fast enough, the values
`exp(z ζ j - |z|)` have total variation at most `3 + δ`, uniformly in `z`.
-/

namespace StrongKreissMatrices

open Finset

/-- The normalised exponential `exp(z ζ - |z|)`. -/
noncomputable def dampedExp (z ζ : ℂ) : ℂ := Complex.exp (z * ζ - ‖z‖)

/-- A unimodular sequence whose distances to `1` decrease faster than quadratically, with constant
`c`. -/
structure IsTower (ζ : ℕ → ℂ) (c : ℝ) : Prop where
  norm_eq : ∀ j, ‖ζ j‖ = 1
  sixth : ∀ j, ‖ζ (j + 1) - 1‖ ≤ ‖ζ j - 1‖ / 6
  square : ∀ j, ‖ζ (j + 1) - 1‖ ≤ c * ‖ζ j - 1‖ ^ 2

theorem IsTower.antitone {ζ : ℕ → ℂ} {c : ℝ} (h : IsTower ζ c) : Antitone fun j => ‖ζ j - 1‖ :=
  antitone_nat_of_succ_le fun j => by
    have := h.sixth j
    have := norm_nonneg (ζ j - 1)
    linarith

theorem IsTower.sixth_of_lt {ζ : ℕ → ℂ} {c : ℝ} (h : IsTower ζ c) {i j : ℕ} (hij : i < j) :
    ‖ζ j - 1‖ ≤ ‖ζ i - 1‖ / 6 :=
  (h.antitone (show i + 1 ≤ j from hij)).trans (h.sixth i)

theorem dampedExp_re_nonpos {z ζ : ℂ} (hζ : ‖ζ‖ = 1) : (z * ζ - ‖z‖).re ≤ 0 := by
  have := Complex.re_le_norm (z * ζ)
  rw [norm_mul, hζ, mul_one] at this
  simpa using this

theorem norm_dampedExp_le_one {z ζ : ℂ} (hζ : ‖ζ‖ = 1) : ‖dampedExp z ζ‖ ≤ 1 := by
  rw [dampedExp, Complex.norm_exp, Real.exp_le_one_iff]
  exact dampedExp_re_nonpos hζ

theorem norm_dampedExp_sub_le {z ζ η : ℂ} (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    ‖dampedExp z ζ - dampedExp z η‖ ≤ ‖z‖ * ‖ζ - η‖ := by
  have hc : Convex ℝ {w : ℂ | w.re ≤ 0} := convex_halfSpace_re_le 0
  have := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.exp) (f' := Complex.exp)
    (C := 1) (fun w _ => (Complex.hasDerivAt_exp w).hasDerivWithinAt)
    (fun w hw => by rw [Complex.norm_exp, Real.exp_le_one_iff]; exact hw)
    (dampedExp_re_nonpos (z := z) hη) (dampedExp_re_nonpos (z := z) hζ)
  rw [dampedExp, dampedExp]
  refine this.trans (le_of_eq ?_)
  rw [one_mul, ← norm_mul]
  congr 1; ring

/-- Gaussian decay away from the peak. -/
theorem norm_dampedExp_le_of_far {z ζ : ℂ} (hζ : ‖ζ‖ = 1) (hz : 0 < ‖z‖) {D M : ℝ} (hD : 0 ≤ D)
    (hfar : ‖z‖ * D / 3 ≤ ‖z * ζ - ‖z‖‖) (hM : 18 * M ≤ ‖z‖ * D ^ 2) :
    ‖dampedExp z ζ‖ ≤ Real.exp (-M) := by
  rw [dampedExp, Complex.norm_exp]
  apply Real.exp_le_exp.2
  set r := ‖z‖ with hr
  have hn : (z * ζ).re ^ 2 + (z * ζ).im ^ 2 = r ^ 2 := by
    have : ‖z * ζ‖ ^ 2 = r ^ 2 := by rw [norm_mul, hζ, mul_one]
    rw [← this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hs : ‖z * ζ - r‖ ^ 2 = 2 * r * (r - (z * ζ).re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination hn
  have h2 : (r * D / 3) ^ 2 ≤ 2 * r * (r - (z * ζ).re) := by
    rw [← hs]; gcongr
  have h3 : r * D ^ 2 / 18 ≤ r - (z * ζ).re := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * r by positivity)
    calc _ = (r * D / 3) ^ 2 := by ring
      _ ≤ _ := h2
  rw [Complex.sub_re, Complex.ofReal_re]
  linarith

/-- Along a tower there is one index `q` such that the exponentials before `q` are small, and the
differences after `q` are small. -/
theorem IsTower.exists_index {ζ : ℕ → ℂ} {c : ℝ} (h : IsTower ζ c) (hc : 0 ≤ c) {M η : ℝ}
    (hη : Real.exp (-M) ≤ η) (hcM : 18 * (c * M) ≤ η) {z : ℂ} (hz : 0 < ‖z‖) (d : ℕ) :
    ∃ q : ℕ, (∀ i < q, i < d → ‖dampedExp z (ζ i)‖ ≤ η) ∧
      ∀ i, q < i → i < d → ‖dampedExp z (ζ i) - dampedExp z (ζ (i + 1))‖ ≤ 2 * η := by
  set r := ‖z‖ with hr
  have sep : ∀ i j, r * (‖ζ i - 1‖ - ‖ζ j - 1‖) - ‖z * ζ j - r‖ ≤ ‖z * ζ i - r‖ := by
    intro i j
    have h1 : ‖ζ i - 1‖ - ‖ζ j - 1‖ ≤ ‖ζ i - ζ j‖ := by
      have := norm_sub_norm_le (ζ i - 1) (ζ j - 1)
      rwa [sub_sub_sub_cancel_right] at this
    have h2 : r * ‖ζ i - ζ j‖ ≤ ‖z * ζ i - r‖ + ‖z * ζ j - r‖ := by
      rw [hr, ← norm_mul]
      calc _ = ‖(z * ζ i - ‖z‖) - (z * ζ j - ‖z‖)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have := mul_le_mul_of_nonneg_left h1 hz.le
    linarith
  by_cases hp : ∃ p, 18 * M ≤ r * ‖ζ p - 1‖ ^ 2 ∧ ‖z * ζ p - r‖ < r * ‖ζ p - 1‖ / 3
  · obtain ⟨p, hp1, hp2⟩ := hp
    have hDp := norm_nonneg (ζ p - 1)
    have after : ∀ i, p < i → ‖dampedExp z (ζ i)‖ ≤ η := by
      intro i hi
      refine (norm_dampedExp_le_of_far (h.norm_eq i) hz hDp ?_ hp1).trans hη
      have h1 := h.sixth_of_lt hi
      have h2 := sep p i
      have h3 := mul_le_mul_of_nonneg_left h1 hz.le
      have := mul_nonneg hz.le hDp
      linarith
    refine ⟨p, fun i hi _ => ?_, fun i hi _ => ?_⟩
    · have h1 := h.sixth_of_lt hi
      have hDi := norm_nonneg (ζ i - 1)
      refine (norm_dampedExp_le_of_far (h.norm_eq i) hz hDi ?_ (hp1.trans ?_)).trans hη
      · have h2 := sep i p
        have h3 := mul_le_mul_of_nonneg_left h1 hz.le
        have := mul_nonneg hz.le hDi
        linarith
      · have := h.antitone hi.le
        gcongr
    · have a := after i hi
      have b := after (i + 1) (by omega)
      exact (norm_sub_le _ _).trans (by linarith)
  · push Not at hp
    have far : ∀ i, 18 * M ≤ r * ‖ζ i - 1‖ ^ 2 → ‖dampedExp z (ζ i)‖ ≤ η := fun i hi =>
      (norm_dampedExp_le_of_far (h.norm_eq i) hz (norm_nonneg _) (hp i hi) hi).trans hη
    by_cases hk : ∃ k, r * ‖ζ k - 1‖ ^ 2 < 18 * M
    · classical
      refine ⟨Nat.find hk, fun i hi _ => far i (not_lt.1 (Nat.find_min hk hi)), fun i hi _ => ?_⟩
      have hkk := Nat.find_spec hk
      set k := Nat.find hk
      have a1 := h.antitone (show k + 1 ≤ i from hi)
      have a2 := h.antitone (show k + 1 ≤ i + 1 by omega)
      have a3 := h.square k
      have a4 : ‖ζ i - ζ (i + 1)‖ ≤ ‖ζ i - 1‖ + ‖ζ (i + 1) - 1‖ := by
        calc _ = ‖(ζ i - 1) - (ζ (i + 1) - 1)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      simp only at a1 a2
      calc _ ≤ r * ‖ζ i - ζ (i + 1)‖ := norm_dampedExp_sub_le (h.norm_eq _) (h.norm_eq _)
        _ ≤ r * (2 * (c * ‖ζ k - 1‖ ^ 2)) := by gcongr; linarith
        _ = 2 * c * (r * ‖ζ k - 1‖ ^ 2) := by ring
        _ ≤ 2 * c * (18 * M) := by gcongr
        _ ≤ 2 * η := by linarith
    · push Not at hk
      exact ⟨d, fun i _ _ => far i (hk i), fun i h1 h2 => absurd h1 (by omega)⟩

/-- The combinatorial part of the variation estimate. -/
theorem tail_variation_le {F : ℕ → ℂ} (hF : ∀ i, ‖F i‖ ≤ 1) {η : ℝ} (hη : 0 ≤ η) {d q : ℕ}
    (h1 : ∀ i < q, i < d → ‖F i‖ ≤ η) (h2 : ∀ i, q < i → i < d → ‖F i - F (i + 1)‖ ≤ 2 * η)
    {j : ℕ} (hj : j < d) :
    ‖F j‖ + ∑ i ∈ Ico j (d - 1), ‖F i - F (i + 1)‖ ≤ 3 + 2 * d * η := by
  have term : ∀ i ∈ Ico j (d - 1), ‖F i - F (i + 1)‖
      ≤ 2 * η + (if i + 1 = q then 1 else 0) + (if i = q then 2 else 0) := by
    intro i hi
    have hid : i + 1 < d := by have := (mem_Ico.1 hi).2; omega
    have tri := norm_sub_le (F i) (F (i + 1))
    have a := hF i
    have b := hF (i + 1)
    rcases lt_trichotomy i q with hq | hq | hq
    · have c := h1 i hq (by omega)
      by_cases e : i + 1 = q
      · rw [ite_eq_left e, ite_eq_right hq.ne]; linarith
      · have := h1 (i + 1) (by omega) hid
        rw [ite_eq_right e, ite_eq_right hq.ne]; linarith
    · rw [ite_eq_right (by omega), ite_eq_left hq]; linarith
    · rw [ite_eq_right (by omega), ite_eq_right hq.ne']
      have := h2 i hq (by omega)
      linarith
  have s1 : ∑ i ∈ Ico j (d - 1), (if i + 1 = q then (1 : ℝ) else 0) ≤ if j < q then 1 else 0 := by
    rcases q with _ | q
    · simp
    · simp only [Nat.add_right_cancel_iff, sum_ite_eq', mem_Ico]
      split_ifs with a b <;> first | exact le_rfl | exact zero_le_one | omega
  have s2 : ∑ i ∈ Ico j (d - 1), (if i = q then (2 : ℝ) else 0) ≤ 2 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  have s3 : ∑ _i ∈ Ico j (d - 1), 2 * η ≤ 2 * (d - 1) * η := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((d - 1 - j : ℕ) : ℝ) ≤ d - 1 := by
      have h : ((d - 1 - j : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast (by omega : d - 1 - j + 1 ≤ d)
      linarith
    nlinarith
  have f : ‖F j‖ ≤ η + if j < q then 0 else 1 := by
    split_ifs with a
    · have := h1 j a hj; linarith
    · have := hF j; linarith
  have tot := sum_le_sum term
  rw [sum_add_distrib, sum_add_distrib] at tot
  have e : (if j < q then (0 : ℝ) else 1) + (if j < q then 1 else 0) = 1 := by
    split_ifs <;> norm_num
  nlinarith

/-- The angles of the tower. -/
noncomputable def towerAngle (Q j : ℕ) : ℝ :=
  Real.pi * (if Even j then 2 else 1) / (Q : ℝ) ^ (2 ^ (j + 1) - 1)

/-- The points of the tower. -/
noncomputable def towerPoint (Q j : ℕ) : ℂ := Complex.exp (Complex.I * towerAngle Q j)

theorem norm_towerPoint (Q j : ℕ) : ‖towerPoint Q j‖ = 1 := by
  rw [towerPoint, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem towerPoint_pow_self {Q : ℕ} (hQ : 0 < Q) (j : ℕ) :
    towerPoint Q j ^ Q ^ (2 ^ (j + 1) - 1) = (-1) ^ j := by
  have hq : ((Q : ℂ) ^ (2 ^ (j + 1) - 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hQ.ne')
  rw [towerPoint, ← Complex.exp_nat_mul, towerAngle]
  have e : (((Q ^ (2 ^ (j + 1) - 1) : ℕ)) : ℂ) * (Complex.I * ((Real.pi * (if Even j then 2 else 1)
      / (Q : ℝ) ^ (2 ^ (j + 1) - 1) : ℝ) : ℂ))
      = Real.pi * (if Even j then 2 else 1) * Complex.I := by
    push_cast
    split_ifs <;> field_simp <;> norm_num
  rw [e]
  split_ifs with h
  · rw [h.neg_one_pow, mul_comm (Real.pi : ℂ) 2, Complex.exp_two_pi_mul_I]
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, mul_one, Complex.exp_pi_mul_I]

theorem towerPoint_pow {Q : ℕ} (hQ : Odd Q) {j d : ℕ} (hj : j ≤ d) :
    towerPoint Q j ^ Q ^ (2 ^ (d + 1) - 1) = (-1) ^ j := by
  have hle : 2 ^ (j + 1) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ (d + 1) - 1 = (2 ^ (j + 1) - 1) + (2 ^ (d + 1) - 2 ^ (j + 1)) := by
    have := Nat.one_le_two_pow (n := j + 1)
    omega
  rw [e, pow_add Q, pow_mul, towerPoint_pow_self hQ.pos, ← pow_mul, mul_comm, pow_mul,
    (hQ.pow).neg_one_pow]

theorem towerPoint_isTower {Q : ℕ} (hQ : 24 ≤ Q) : IsTower (towerPoint Q) (2 / Q) := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hQ24 : (24 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  set P : ℕ → ℝ := fun j => (Q : ℝ) ^ (2 ^ (j + 1) - 1) with hP
  have P0 : ∀ j, 0 < P j := fun j => by positivity
  have Pge : ∀ j, (Q : ℝ) ≤ P j := fun j => by
    calc (Q : ℝ) = (Q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ j + 1 by omega)
        omega)
  have Ps : ∀ j, P (j + 1) = Q * P j ^ 2 := fun j => by
    simp only [hP]
    rw [← pow_mul, ← pow_succ']
    congr 1
    have := Nat.one_le_two_pow (n := j + 1)
    rw [pow_succ 2 (j + 1)]; omega
  have up : ∀ j, ‖towerPoint Q j - 1‖ ≤ 2 * Real.pi / P j := by
    intro j
    rw [towerPoint, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
    have a := Real.abs_sin_le_abs (x := towerAngle Q j / 2)
    have hA : towerAngle Q j ≤ 2 * Real.pi / P j := by
      rw [towerAngle, mul_comm (2 : ℝ)]
      gcongr
      split_ifs <;> norm_num
    have hA0 : 0 ≤ towerAngle Q j := by
      rw [towerAngle]; split_ifs <;> positivity
    rw [abs_of_nonneg (by positivity : 0 ≤ towerAngle Q j / 2)] at a
    linarith
  have lo : ∀ j, 2 / P j ≤ ‖towerPoint Q j - 1‖ := by
    intro j
    rw [towerPoint, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
    have hA : towerAngle Q j ≤ Real.pi := by
      rw [towerAngle, div_le_iff₀ (P0 j)]
      have := Pge j
      split_ifs <;> nlinarith
    have hA1 : Real.pi / P j ≤ towerAngle Q j := by
      rw [towerAngle]
      gcongr
      split_ifs <;> linarith
    have hA0 : 0 ≤ Real.pi / P j := by have := P0 j; positivity
    have a := Real.mul_le_sin (x := towerAngle Q j / 2) (by linarith) (by linarith)
    have b := le_abs_self (Real.sin (towerAngle Q j / 2))
    have c : 2 / Real.pi * (Real.pi / P j / 2) ≤ 2 / Real.pi * (towerAngle Q j / 2) := by gcongr
    have e : 2 / Real.pi * (Real.pi / P j / 2) = 1 / P j := by
      have := (P0 j).ne'
      field_simp
    have e2 : 2 / P j = 2 * (1 / P j) := by ring
    rw [e2]; linarith
  refine ⟨norm_towerPoint Q, fun j => (up (j + 1)).trans ?_, fun j => (up (j + 1)).trans ?_⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right (lo j) (by norm_num))
    have h0 := P0 j
    rw [Ps, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * Real.pi * 6 ≤ 2 * (Q * P j) := by nlinarith [Pge j]
    nlinarith
  · have h0 := P0 j
    calc 2 * Real.pi / P (j + 1) ≤ 8 / P (j + 1) := by gcongr; linarith
      _ = 2 / Q * (2 / P j) ^ 2 := by rw [Ps]; field_simp; norm_num
      _ ≤ _ := by gcongr; exact lo j

/-- **Unimodular points with small exponential variation and alternating common power.**  For every
length `d` and every `δ > 0` there are unimodular `ζ 0, …, ζ (d-1)` with `ζ j ^ N = (-1)^j` for one
`N`, whose normalised exponentials have tail variation at most `3 + δ` for all `z`. -/
theorem exists_tower (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ζ : ℕ → ℂ) (N : ℕ), (∀ j, ‖ζ j‖ = 1) ∧ (∀ j < d, ζ j ^ N = (-1) ^ j) ∧
      ∀ z : ℂ, ∀ j < d, ‖dampedExp z (ζ j)‖
        + ∑ i ∈ Ico j (d - 1), ‖dampedExp z (ζ i) - dampedExp z (ζ (i + 1))‖ ≤ 3 + δ := by
  set η : ℝ := δ / (2 * (d + 1)) with hηd
  have hη : 0 < η := by positivity
  set M : ℝ := max 0 (-Real.log η) with hM
  have hM0 : 0 ≤ M := le_max_left _ _
  have hMη : Real.exp (-M) ≤ η := by
    rw [← Real.le_log_iff_exp_le hη]
    have := le_max_right 0 (-Real.log η)
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (18 * M / η)
  set Q := 2 * (m + 12) + 1 with hQ
  have hQo : Odd Q := ⟨m + 12, rfl⟩
  have hT := towerPoint_isTower (Q := Q) (by omega)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQo.pos
  refine ⟨towerPoint Q, Q ^ (2 ^ (d + 1) - 1), norm_towerPoint Q,
    fun j hj => towerPoint_pow hQo hj.le, fun z j hj => ?_⟩
  have hdη : 2 * (d : ℝ) * η ≤ δ := by
    rw [hηd, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dampedExp]; linarith
  have hcM : 18 * (2 / (Q : ℝ) * M) ≤ η := by
    have h1 : 18 * M < m * η := (div_lt_iff₀ hη).1 hm
    have h2 : (Q : ℝ) = 2 * (m + 12) + 1 := by rw [hQ]; push_cast; ring
    have h3 : 18 * (2 / (Q : ℝ) * M) = 2 * (18 * M) / Q := by ring
    rw [h3, div_le_iff₀ hQ0, h2]
    nlinarith
  obtain ⟨q, h1, h2⟩ := hT.exists_index (by positivity) hMη hcM (norm_pos_iff.2 hz) d
  exact (tail_variation_le (fun i => norm_dampedExp_le_one (norm_towerPoint Q i)) hη.le h1 h2
    hj).trans (by linarith)

end StrongKreissMatrices
