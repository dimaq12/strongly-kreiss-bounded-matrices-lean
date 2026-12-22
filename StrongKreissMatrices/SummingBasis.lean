import StrongKreissMatrices.StrongKreissCondition
import StrongKreissMatrices.UnimodularTower

/-!
# Diagonal operators in a conditional basis of `ℓ¹_d`

In the basis `e 0 - e 1, …, e (d-2) - e (d-1), e (d-1)` of `ℓ¹_d` a diagonal operator has norm equal
to the largest tail variation of its eigenvalue sequence.  With the eigenvalues of
`exists_tower` this gives strong Kreiss constant at most `3 + δ`, while one power has norm
`2 d - 1`.
-/

namespace StrongKreissMatrices

open Finset

/-- The space `ℂ^d` with the norm `∑ |x i|`. -/
abbrev EllOne (d : ℕ) : Type := PiLp 1 (fun _ : Fin d => ℂ)

/-- The coordinates of `x`, continued by zero. -/
noncomputable def coord {d : ℕ} (x : EllOne d) (j : ℕ) : ℂ := if h : j < d then x ⟨j, h⟩ else 0

theorem coord_fin {d : ℕ} (x : EllOne d) (i : Fin d) : coord x i = x i := by simp [coord]

theorem norm_eq_sum_coord {d : ℕ} (x : EllOne d) : ‖x‖ = ∑ i ∈ range d, ‖coord x i‖ := by
  rw [PiLp.norm_eq_of_L1, ← Fin.sum_univ_eq_sum_range (fun i => ‖coord x i‖) d]
  exact sum_congr rfl fun i _ => by rw [coord_fin]

theorem coord_add {d : ℕ} (x y : EllOne d) (j : ℕ) : coord (x + y) j = coord x j + coord y j := by
  by_cases h : j < d <;> simp [coord, h]

theorem coord_smul {d : ℕ} (c : ℂ) (x : EllOne d) (j : ℕ) : coord (c • x) j = c * coord x j := by
  by_cases h : j < d <;> simp [coord, h]

/-- The value of the diagonal operator with eigenvalues `ξ` at the coordinate `i`. -/
noncomputable def summingValue {d : ℕ} (ξ : ℕ → ℂ) (x : EllOne d) (i : ℕ) : ℂ :=
  ξ i * coord x i + (ξ i - ξ (i - 1)) * ∑ j ∈ range i, coord x j

/-- The operator on `ℓ¹_d` which multiplies the `i`-th vector of the basis
`e 0 - e 1, …, e (d-2) - e (d-1), e (d-1)` by `ξ i`. -/
noncomputable def summingMul (d : ℕ) (ξ : ℕ → ℂ) : EllOne d →L[ℂ] EllOne d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 1 fun i : Fin d => summingValue ξ x i
      map_add' := fun x y => by
        ext i
        simp only [summingValue, coord_add, sum_add_distrib, PiLp.add_apply]
        ring
      map_smul' := fun c x => by
        ext i
        simp only [summingValue, coord_smul, ← mul_sum, PiLp.smul_apply, RingHom.id_apply,
          smul_eq_mul]
        ring }

theorem coord_summingMul {d : ℕ} (ξ : ℕ → ℂ) (x : EllOne d) {i : ℕ} (hi : i < d) :
    coord (summingMul d ξ x) i = summingValue ξ x i := by
  rw [coord, dite_eq_left hi]; rfl

theorem ext_coord {d : ℕ} {x y : EllOne d} (h : ∀ i < d, coord x i = coord y i) : x = y := by
  ext i
  have := h i i.isLt
  rwa [coord_fin, coord_fin] at this

/-- The basis vectors `e i - e (i+1)` (with `e d = 0`) are eigenvectors. -/
theorem summingMul_basis {d : ℕ} (ξ : ℕ → ℂ) {i : ℕ} {x : EllOne d}
    (hx : ∀ j < d, coord x j = (if j = i then 1 else 0) - if j = i + 1 then 1 else 0) :
    summingMul d ξ x = ξ i • x := by
  refine ext_coord fun k hk => ?_
  rw [coord_summingMul ξ x hk, coord_smul, summingValue, hx k hk]
  have hs : ∑ j ∈ range k, coord x j = if k = i + 1 then 1 else 0 := by
    rw [sum_congr rfl fun j hj => hx j ((mem_range.1 hj).trans hk), sum_sub_distrib,
      sum_ite_eq', sum_ite_eq']
    simp only [mem_range]
    split_ifs <;> first | omega | norm_num
  rw [hs]
  rcases lt_trichotomy k (i + 1) with h | h | h
  · by_cases h2 : k = i
    · subst h2; simp
    · simp [h2, h.ne]
  · subst h; simp; ring
  · simp [show k ≠ i by omega, h.ne']

theorem sum_coord_summingMul {d : ℕ} (ξ : ℕ → ℂ) (x : EllOne d) {i : ℕ} (hi : i ≤ d) :
    ∑ j ∈ range i, coord (summingMul d ξ x) j = ξ (i - 1) * ∑ j ∈ range i, coord x j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ih (by omega), coord_summingMul ξ x (by omega), sum_range_succ,
      Nat.add_sub_cancel, summingValue]
    ring

theorem summingMul_mul (d : ℕ) (ξ η : ℕ → ℂ) :
    summingMul d ξ * summingMul d η = summingMul d (fun k => ξ k * η k) := by
  ext1 x
  refine ext_coord fun i hi => ?_
  rw [mul_apply_eq_comp, coord_summingMul _ _ hi, coord_summingMul _ _ hi,
    summingValue, sum_coord_summingMul η x hi.le, coord_summingMul _ _ hi, summingValue,
    summingValue]
  ring

theorem summingMul_one (d : ℕ) : summingMul d (fun _ => 1) = 1 := by
  ext1 x
  refine ext_coord fun i hi => ?_
  rw [coord_summingMul _ _ hi, summingValue]
  simp

theorem summingMul_congr {d : ℕ} {ξ η : ℕ → ℂ} (h : ∀ k < d, ξ k = η k) :
    summingMul d ξ = summingMul d η := by
  ext1 x
  refine ext_coord fun i hi => ?_
  rw [coord_summingMul _ _ hi, coord_summingMul _ _ hi, summingValue, summingValue, h i hi,
    h (i - 1) (by omega)]

theorem summingMul_add (d : ℕ) (ξ η : ℕ → ℂ) :
    summingMul d (fun k => ξ k + η k) = summingMul d ξ + summingMul d η := by
  ext1 x
  refine ext_coord fun i hi => ?_
  rw [add_apply, coord_add, coord_summingMul _ _ hi, coord_summingMul _ _ hi,
    coord_summingMul _ _ hi, summingValue, summingValue, summingValue]
  ring

theorem summingMul_smul (d : ℕ) (c : ℂ) (ξ : ℕ → ℂ) :
    summingMul d (fun k => c * ξ k) = c • summingMul d ξ := by
  ext1 x
  refine ext_coord fun i hi => ?_
  rw [smul_apply, coord_smul, coord_summingMul _ _ hi, coord_summingMul _ _ hi,
    summingValue, summingValue]
  ring

theorem summingMul_pow (d : ℕ) (ξ : ℕ → ℂ) (N : ℕ) :
    summingMul d ξ ^ N = summingMul d (fun k => ξ k ^ N) := by
  induction N with
  | zero => simp only [pow_zero]; exact (summingMul_one d).symm
  | succ N ih => rw [pow_succ, ih, summingMul_mul]; simp only [pow_succ]

/-- The diagonal calculus as a homomorphism on `ℂ^d`. -/
noncomputable def summingHom (d : ℕ) : (Fin d → ℂ) →ₐ[ℂ] (EllOne d →L[ℂ] EllOne d) :=
  AlgHom.ofLinearMap
    { toFun := fun f => summingMul d fun k => if h : k < d then f ⟨k, h⟩ else 0
      map_add' := fun f g => by
        rw [← summingMul_add]
        exact summingMul_congr fun k hk => by simp [hk]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← summingMul_smul]
        exact summingMul_congr fun k hk => by simp [hk] }
    ((summingMul_congr fun k hk => by simp [hk]).trans (summingMul_one d))
    fun f g => by
      refine Eq.trans ?_ (summingMul_mul d _ _).symm
      exact summingMul_congr fun k hk => by simp [hk]

theorem exp_summingMul (d : ℕ) (ξ : ℕ → ℂ) :
    NormedSpace.exp (summingMul d ξ) = summingMul d (fun k => Complex.exp (ξ k)) := by
  have hc : Continuous (summingHom d) :=
    (summingHom d).toLinearMap.continuous_of_finiteDimensional
  have h := NormedSpace.map_exp (summingHom d) hc (fun i : Fin d => ξ i)
  have e1 : summingHom d (fun i : Fin d => ξ i) = summingMul d ξ :=
    summingMul_congr fun k hk => by simp [hk]
  have e2 : summingHom d (NormedSpace.exp fun i : Fin d => ξ i)
      = summingMul d (fun k => Complex.exp (ξ k)) :=
    summingMul_congr fun k hk => by simp [hk, Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [← e1, ← h, e2]

/-- The norm is at most the largest tail variation. -/
theorem norm_summingMul_le (d : ℕ) (ξ : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j < d, ‖ξ j‖ + ∑ i ∈ Ico j (d - 1), ‖ξ i - ξ (i + 1)‖ ≤ C) : ‖summingMul d ξ‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  rw [norm_eq_sum_coord, norm_eq_sum_coord, mul_sum]
  calc _ ≤ ∑ i ∈ range d, (‖ξ i‖ * ‖coord x i‖
        + ∑ j ∈ range i, ‖ξ i - ξ (i - 1)‖ * ‖coord x j‖) := by
        refine sum_le_sum fun i hi => ?_
        rw [coord_summingMul _ _ (mem_range.1 hi), summingValue, ← mul_sum]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        gcongr
        exact norm_sum_le _ _
    _ = ∑ j ∈ range d, (‖ξ j‖ + ∑ i ∈ Ico (j + 1) d, ‖ξ i - ξ (i - 1)‖) * ‖coord x j‖ := by
        rw [sum_add_distrib]
        simp only [add_mul, sum_mul, sum_add_distrib]
        congr 1
        refine sum_comm' fun i j => ?_
        simp only [mem_range, mem_Ico]
        omega
    _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        have hjd := mem_range.1 hj
        gcongr
        refine le_trans (le_of_eq ?_) (h j hjd)
        congr 1
        rw [show d = (d - 1) + 1 by omega, ← sum_Ico_add' (fun i => ‖ξ i - ξ (i - 1)‖) j (d - 1) 1]
        refine sum_congr rfl fun i _ => ?_
        rw [Nat.add_sub_cancel, norm_sub_rev]

/-- The first unit vector tests the full variation. -/
theorem le_norm_summingMul {d : ℕ} (hd : 1 ≤ d) (ξ : ℕ → ℂ) :
    ‖ξ 0‖ + ∑ i ∈ range (d - 1), ‖ξ i - ξ (i + 1)‖ ≤ ‖summingMul d ξ‖ := by
  set x : EllOne d := WithLp.toLp 1 fun i : Fin d => if (i : ℕ) = 0 then 1 else 0 with hx
  have hc : ∀ j < d, coord x j = if j = 0 then 1 else 0 := fun j hj => by
    rw [coord, dite_eq_left hj]
  have hs : ∀ i, i < d → ∑ j ∈ range (i + 1), coord x j = 1 := by
    intro i hi
    rw [sum_congr rfl fun j hj => hc j (by have := mem_range.1 hj; omega), sum_ite_eq']
    simp
  have split : ∀ g : ℕ → ℝ, ∑ i ∈ range d, g i = ∑ i ∈ range (d - 1), g (i + 1) + g 0 := by
    intro g
    have := sum_range_succ' g (d - 1)
    rwa [show d - 1 + 1 = d by omega] at this
  have hxn : ‖x‖ = 1 := by
    rw [norm_eq_sum_coord, split, hc 0 (by omega)]
    rw [sum_eq_zero fun j hj => ?_]
    · simp
    · rw [hc (j + 1) (by have := mem_range.1 hj; omega)]; simp
  have h := (summingMul d ξ).le_opNorm x
  rw [hxn, mul_one, norm_eq_sum_coord] at h
  refine le_trans (le_of_eq ?_) h
  rw [split, add_comm ‖ξ 0‖]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hid : i + 1 < d := by have := mem_range.1 hi; omega
    have e : coord ((summingMul d ξ) x) (i + 1) = ξ (i + 1) - ξ i := by
      rw [coord_summingMul _ _ hid, summingValue, hc _ hid, hs i (by omega)]
      simp
    rw [norm_sub_rev, ← e]
  · have e : coord ((summingMul d ξ) x) 0 = ξ 0 := by
      rw [coord_summingMul _ _ (by omega), summingValue, hc 0 (by omega)]
      simp
    rw [← e]

/-- **Linear growth on `ℓ¹_d` at a fixed strong Kreiss constant.**  For every `d ≥ 1` and `δ > 0`
there is an operator `T` on `ℓ¹_d` with `‖exp(z T)‖ ≤ (3 + δ) e^{|z|}` for all `z`, whose powers
are bounded by `2 d - 1`, a bound attained at some power `N`; moreover `T ^ (2 N) = 1`. -/
theorem ellOne_linear_growth {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T : EllOne d →L[ℂ] EllOne d) (N : ℕ), ExpBound T (3 + δ) ∧ ‖T ^ N‖ = 2 * d - 1 ∧
      (∀ m : ℕ, ‖T ^ m‖ ≤ 2 * d - 1) ∧ T ^ (2 * N) = 1 := by
  obtain ⟨ζ, N, h1, hN, hV⟩ := exists_tower d hδ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hup : ∀ m : ℕ, ‖summingMul d ζ ^ m‖ ≤ 2 * d - 1 := by
    intro m
    rw [summingMul_pow]
    have n1 : ∀ j, ‖ζ j ^ m‖ = 1 := fun j => by rw [norm_pow, h1, one_pow]
    refine norm_summingMul_le d _ (by linarith) fun j hj => ?_
    calc _ ≤ 1 + ∑ _i ∈ Ico j (d - 1), (2 : ℝ) := by
          gcongr with i hi
          · exact (n1 j).le
          · refine (norm_sub_le _ _).trans ?_
            rw [n1, n1]; norm_num
      _ ≤ _ := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
          have h : ((d - 1 - j : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast (by omega : d - 1 - j + 1 ≤ d)
          linarith
  refine ⟨summingMul d ζ, N, fun z => ?_, le_antisymm (hup N) ?_, hup, ?_⟩
  · have e : NormedSpace.exp (z • summingMul d ζ)
        = ((Real.exp ‖z‖ : ℝ) : ℂ) • summingMul d (fun k => dampedExp z (ζ k)) := by
      rw [← summingMul_smul, ← summingMul_smul, exp_summingMul]
      refine summingMul_congr fun k _ => ?_
      rw [dampedExp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; ring
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    gcongr
    exact norm_summingMul_le d _ (by linarith) (hV z)
  · rw [summingMul_pow, summingMul_congr hN]
    refine le_trans (le_of_eq ?_) (le_norm_summingMul hd _)
    have t : ∀ i ∈ range (d - 1), ‖(-1 : ℂ) ^ i - (-1) ^ (i + 1)‖ = 2 := by
      intro i _
      rw [pow_succ, mul_neg_one, sub_neg_eq_add, ← two_mul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, mul_one]
      norm_num
    rw [sum_congr rfl t, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hd]
    simp
    ring
  · rw [mul_comm, pow_mul, summingMul_pow d ζ N, summingMul_congr hN, summingMul_pow,
      ← summingMul_one d]
    refine summingMul_congr fun k _ => ?_
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num

end StrongKreissMatrices
