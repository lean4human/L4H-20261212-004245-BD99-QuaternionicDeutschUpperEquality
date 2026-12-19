import Target

open MeasureTheory

private lemma bd99_inner_self_re {Q : Type*} [NormedAddCommGroup Q]
    (inner : Q → Q → Quaternion ℝ)
    (hnonneg : ∀ x : Q, 0 ≤ (inner x x).re)
    (hnorm : ∀ x : Q, ‖x‖ = Real.sqrt (inner x x).re)
    (x : Q) : (inner x x).re = ‖x‖ ^ 2 := by
  rw [hnorm x, Real.sq_sqrt (hnonneg x)]

private lemma bd99_inner_add_right {Q : Type*} [NormedAddCommGroup Q]
    (inner : Q → Q → Quaternion ℝ)
    (hadd : ∀ x y z : Q, inner (x + y) z = inner x z + inner y z)
    (hsym : ∀ x y : Q, inner x y = star (inner y x))
    (x y z : Q) : inner x (y + z) = inner x y + inner x z := by
  rw [hsym x (y + z), hadd y z x, star_add, ← hsym x y, ← hsym x z]

private lemma bd99_inner_smul_left {Q : Type*} [NormedAddCommGroup Q] [Module (Quaternion ℝ)ᵐᵒᵖ Q]
    (inner : Q → Q → Quaternion ℝ)
    (hsmul : ∀ (x y : Q) (q : Quaternion ℝ), inner x ((MulOpposite.op q) • y) = inner x y * q)
    (hsym : ∀ x y : Q, inner x y = star (inner y x))
    (x y : Q) (q : Quaternion ℝ) :
    inner ((MulOpposite.op q) • x) y = star q * inner x y := by
  rw [hsym ((MulOpposite.op q) • x) y, hsmul y x q, star_mul, ← hsym x y]

private lemma bd99_quat_normSq_eq (a : Quaternion ℝ) : Quaternion.normSq a = ‖a‖ ^ 2 := by
  have hdef : ‖a‖ = Real.sqrt (Quaternion.normSq a) := rfl
  rw [hdef, Real.sq_sqrt Quaternion.normSq_nonneg]

private lemma bd99_quat_mul_star_re (a : Quaternion ℝ) : (a * star a).re = ‖a‖ ^ 2 := by
  rw [← bd99_quat_normSq_eq]
  simp [Quaternion.normSq_def']
  ring

private lemma bd99_quat_star_mul_re (a : Quaternion ℝ) : (star a * a).re = ‖a‖ ^ 2 := by
  rw [← bd99_quat_normSq_eq]
  simp [Quaternion.normSq_def']
  ring

private lemma bd99_norm_smul_real {Q : Type*} [NormedAddCommGroup Q] [Module (Quaternion ℝ)ᵐᵒᵖ Q]
    (inner : Q → Q → Quaternion ℝ)
    (hre : ∀ x : Q, inner x x = ((inner x x).re : Quaternion ℝ))
    (hnonneg : ∀ x : Q, 0 ≤ (inner x x).re)
    (hsmul : ∀ (x y : Q) (q : Quaternion ℝ), inner x ((MulOpposite.op q) • y) = inner x y * q)
    (hsym : ∀ x y : Q, inner x y = star (inner y x))
    (hnorm : ∀ x : Q, ‖x‖ = Real.sqrt (inner x x).re)
    (c : ℝ) (x : Q) :
    ‖(MulOpposite.op (c : Quaternion ℝ)) • x‖ = |c| * ‖x‖ := by
  have hinner :
      inner ((MulOpposite.op (c : Quaternion ℝ)) • x) ((MulOpposite.op (c : Quaternion ℝ)) • x) =
        ((c ^ 2 * (inner x x).re : ℝ) : Quaternion ℝ) := by
    rw [bd99_inner_smul_left inner hsmul hsym, hsmul, hre x]
    ext <;> simp [sq]; ring
  rw [hnorm, hinner]
  change Real.sqrt (c ^ 2 * (inner x x).re) = |c| * ‖x‖
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← hnorm x]

private lemma bd99_norm_normalize {Q : Type*} [NormedAddCommGroup Q] [Module (Quaternion ℝ)ᵐᵒᵖ Q]
    (inner : Q → Q → Quaternion ℝ)
    (hre : ∀ x : Q, inner x x = ((inner x x).re : Quaternion ℝ))
    (hnonneg : ∀ x : Q, 0 ≤ (inner x x).re)
    (hsmul : ∀ (x y : Q) (q : Quaternion ℝ), inner x ((MulOpposite.op q) • y) = inner x y * q)
    (hsym : ∀ x y : Q, inner x y = star (inner y x))
    (hnorm : ∀ x : Q, ‖x‖ = Real.sqrt (inner x x).re)
    {x : Q} (hx : x ≠ 0) :
    ‖(MulOpposite.op ((‖x‖⁻¹ : ℝ) : Quaternion ℝ)) • x‖ = 1 := by
  rw [bd99_norm_smul_real inner hre hnonneg hsmul hsym hnorm]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

private lemma bd99_cauchy_schwarz {Q : Type*} [NormedAddCommGroup Q] [Module (Quaternion ℝ)ᵐᵒᵖ Q]
    (inner : Q → Q → Quaternion ℝ)
    (hre : ∀ x : Q, inner x x = ((inner x x).re : Quaternion ℝ))
    (hnonneg : ∀ x : Q, 0 ≤ (inner x x).re)
    (hadd : ∀ x y z : Q, inner (x + y) z = inner x z + inner y z)
    (hsmul : ∀ (x y : Q) (q : Quaternion ℝ), inner x ((MulOpposite.op q) • y) = inner x y * q)
    (hsym : ∀ x y : Q, inner x y = star (inner y x))
    (hnorm : ∀ x : Q, ‖x‖ = Real.sqrt (inner x x).re)
    (u v : Q) : ‖inner u v‖ ≤ ‖u‖ * ‖v‖ := by
  set a : Quaternion ℝ := inner u v
  have hquad : ∀ t : ℝ, 0 ≤ ‖u‖ ^ 2 + 2 * t * ‖a‖ ^ 2 + t ^ 2 * ‖a‖ ^ 2 * ‖v‖ ^ 2 := by
    intro t
    set q : Quaternion ℝ := (t : Quaternion ℝ) * star a
    set w : Q := u + (MulOpposite.op q) • v
    have h0 : 0 ≤ (inner w w).re := hnonneg w
    have hexp :
        inner w w =
          inner u u + inner u ((MulOpposite.op q) • v) +
            inner ((MulOpposite.op q) • v) u +
            inner ((MulOpposite.op q) • v) ((MulOpposite.op q) • v) := by
      simp only [w]
      rw [hadd, bd99_inner_add_right inner hadd hsym, bd99_inner_add_right inner hadd hsym]
      abel
    have hterm1 : (inner u ((MulOpposite.op q) • v)).re = t * ‖a‖ ^ 2 := by
      rw [hsmul]
      have hcomm : (a * ((t : Quaternion ℝ) * star a)).re = t * (a * star a).re := by
        simp
        ring
      change (a * ((t : Quaternion ℝ) * star a)).re = t * ‖a‖ ^ 2
      rw [hcomm, bd99_quat_mul_star_re]
    have hterm2 : (inner ((MulOpposite.op q) • v) u).re = t * ‖a‖ ^ 2 := by
      rw [hsym ((MulOpposite.op q) • v) u]
      simpa using hterm1
    have hterm3 :
        (inner ((MulOpposite.op q) • v) ((MulOpposite.op q) • v)).re =
          t ^ 2 * ‖a‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [bd99_inner_smul_left inner hsmul hsym, hsmul, hre v]
      have hmul :
          (star q * (((inner v v).re : Quaternion ℝ) * q)).re =
            (inner v v).re * (star q * q).re := by
        simp
        ring
      rw [hmul, bd99_quat_star_mul_re]
      have hqnorm : ‖q‖ ^ 2 = t ^ 2 * ‖a‖ ^ 2 := by
        simp only [q, norm_mul, Quaternion.norm_coe, norm_star, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hqnorm, bd99_inner_self_re inner hnonneg hnorm v]
      ring
    rw [hexp] at h0
    have hre_add :
        (inner u u + inner u ((MulOpposite.op q) • v) +
          inner ((MulOpposite.op q) • v) u +
          inner ((MulOpposite.op q) • v) ((MulOpposite.op q) • v)).re =
        (inner u u).re + (inner u ((MulOpposite.op q) • v)).re +
          (inner ((MulOpposite.op q) • v) u).re +
          (inner ((MulOpposite.op q) • v) ((MulOpposite.op q) • v)).re := by
      simp
    rw [hre_add, bd99_inner_self_re inner hnonneg hnorm u, hterm1, hterm2, hterm3] at h0
    linarith
  have hsq : ‖a‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    by_cases ha : ‖a‖ = 0
    · rw [ha]
      have hnn : 0 ≤ (‖u‖ * ‖v‖) ^ 2 := sq_nonneg _
      linarith
    · by_cases hv : ‖v‖ = 0
      · exfalso
        have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero ha
        have h := hquad (-(‖u‖ ^ 2 + 1) / (2 * ‖a‖ ^ 2))
        rw [hv] at h
        have hsimp :
            ‖u‖ ^ 2 + 2 * (-(‖u‖ ^ 2 + 1) / (2 * ‖a‖ ^ 2)) * ‖a‖ ^ 2 +
              (-(‖u‖ ^ 2 + 1) / (2 * ‖a‖ ^ 2)) ^ 2 * ‖a‖ ^ 2 * 0 ^ 2 = -1 := by
          field_simp [ne_of_gt ha2]
          ring
        linarith
      · have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero hv
        have h := hquad (-(1 / ‖v‖ ^ 2))
        have hsimp :
            ‖u‖ ^ 2 + 2 * (-(1 / ‖v‖ ^ 2)) * ‖a‖ ^ 2 +
              (-(1 / ‖v‖ ^ 2)) ^ 2 * ‖a‖ ^ 2 * ‖v‖ ^ 2 =
            ‖u‖ ^ 2 - ‖a‖ ^ 2 / ‖v‖ ^ 2 := by
          field_simp [ne_of_gt hv2]
          ring
        rw [hsimp] at h
        have hle : ‖a‖ ^ 2 / ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith
        rw [div_le_iff₀ hv2] at hle
        linarith
  nlinarith [norm_nonneg a, mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private lemma bd99_mass_ge_one {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : X → ℝ)
    (hp_le : ∀ α, p α ≤ 1)
    (hp_int : (∫⁻ α, ENNReal.ofReal (p α) ∂μ) = 1) :
    1 ≤ μ Set.univ := by
  calc
    (1 : ENNReal) = ∫⁻ α, ENNReal.ofReal (p α) ∂μ := hp_int.symm
    _ ≤ ∫⁻ _α, (1 : ENNReal) ∂μ := by
      apply lintegral_mono
      intro α
      exact ENNReal.ofReal_le_one.mpr (hp_le α)
    _ = μ Set.univ := by simp

private lemma bd99_finite_entropy_le_and_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → ℝ)
    (hp_meas : Measurable p)
    (hp_pos : ∀ α, 0 < p α)
    (hp_le : ∀ α, p α ≤ 1)
    (hp_int : (∫⁻ α, ENNReal.ofReal (p α) ∂μ) = 1)
    (hfin : μ Set.univ ≠ ⊤) :
    (∫⁻ α, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ) ≤
      ENNReal.ofReal (Real.log (μ Set.univ).toReal) ∧
    ((∫⁻ α, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ) =
      ENNReal.ofReal (Real.log (μ Set.univ).toReal) ↔
      ∀ᵐ α ∂μ, p α = (μ Set.univ).toReal⁻¹) := by
  set M : ℝ := (μ Set.univ).toReal
  have hM_ge : 1 ≤ M := by
    have h1 : (1 : ENNReal) ≤ μ Set.univ := bd99_mass_ge_one μ p hp_le hp_int
    have h2 := ENNReal.toReal_mono hfin h1
    simpa [M] using h2
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_ge
  set gap : X → ℝ := fun α => p α * Real.log M + M⁻¹ - p α - (-(p α) * Real.log (p α))
  have hgap_nonneg : ∀ α, 0 ≤ gap α := by
    intro α
    have hratio : 0 < M⁻¹ / p α := div_pos (inv_pos.mpr hM_pos) (hp_pos α)
    have hlog := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div (ne_of_gt (inv_pos.mpr hM_pos)) (ne_of_gt (hp_pos α)), Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hp_pos α))
    have hcancel : p α * (M⁻¹ / p α - 1) = M⁻¹ - p α := by
      field_simp [ne_of_gt (hp_pos α)]
    rw [hcancel] at hmul
    simp only [gap]
    linarith
  have hgap_zero_iff : ∀ α, gap α = 0 ↔ p α = M⁻¹ := by
    intro α
    constructor
    · intro h0
      have hratio : 0 < M⁻¹ / p α := div_pos (inv_pos.mpr hM_pos) (hp_pos α)
      by_contra hne
      have hne1 : M⁻¹ / p α ≠ 1 := by
        intro h1
        apply hne
        exact ((div_eq_one_iff_eq (ne_of_gt (hp_pos α))).mp h1).symm
      have hlog := Real.log_lt_sub_one_of_pos hratio hne1
      rw [Real.log_div (ne_of_gt (inv_pos.mpr hM_pos)) (ne_of_gt (hp_pos α)), Real.log_inv] at hlog
      have hmul := mul_lt_mul_of_pos_left hlog (hp_pos α)
      have hcancel : p α * (M⁻¹ / p α - 1) = M⁻¹ - p α := by
        field_simp [ne_of_gt (hp_pos α)]
      rw [hcancel] at hmul
      simp only [gap] at h0
      linarith
    · intro heq
      simp only [gap, heq, Real.log_inv]
      ring
  have hent_nonneg : ∀ α, 0 ≤ -(p α) * Real.log (p α) := by
    intro α
    have hlog : Real.log (p α) ≤ 0 := Real.log_nonpos (le_of_lt (hp_pos α)) (hp_le α)
    nlinarith [hp_pos α]
  have hpt :
      ∀ α,
        ENNReal.ofReal (-(p α) * Real.log (p α)) + ENNReal.ofReal (gap α) +
          ENNReal.ofReal (p α) =
        ENNReal.ofReal (p α * Real.log M) + ENNReal.ofReal M⁻¹ := by
    intro α
    rw [← ENNReal.ofReal_add (hent_nonneg α) (hgap_nonneg α),
      ← ENNReal.ofReal_add (add_nonneg (hent_nonneg α) (hgap_nonneg α)) (le_of_lt (hp_pos α)),
      ← ENNReal.ofReal_add (mul_nonneg (le_of_lt (hp_pos α)) hlogM_nonneg)
        (le_of_lt (inv_pos.mpr hM_pos))]
    congr 1
    simp only [gap]
    ring
  have hmeas_ent : Measurable (fun α => ENNReal.ofReal (-(p α) * Real.log (p α))) :=
    ENNReal.measurable_ofReal.comp ((hp_meas.neg).mul (Real.measurable_log.comp hp_meas))
  have hmeas_gap : Measurable (fun α => ENNReal.ofReal (gap α)) := by
    apply ENNReal.measurable_ofReal.comp
    exact (((hp_meas.mul_const _).add_const _).sub hp_meas).sub
      ((hp_meas.neg).mul (Real.measurable_log.comp hp_meas))
  have hmeas_p : Measurable (fun α => ENNReal.ofReal (p α)) :=
    ENNReal.measurable_ofReal.comp hp_meas
  have hmeas_plog : Measurable (fun α => ENNReal.ofReal (p α * Real.log M)) :=
    ENNReal.measurable_ofReal.comp (hp_meas.mul_const _)
  have hint_eq :
      (∫⁻ α, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ) +
        (∫⁻ α, ENNReal.ofReal (gap α) ∂μ) + 1 =
      ENNReal.ofReal (Real.log M) + 1 := by
    have hL :
        (∫⁻ α, (ENNReal.ofReal (-(p α) * Real.log (p α)) + ENNReal.ofReal (gap α) +
          ENNReal.ofReal (p α)) ∂μ) =
        (∫⁻ α, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ) +
          (∫⁻ α, ENNReal.ofReal (gap α) ∂μ) + 1 := by
      rw [lintegral_add_right _ hmeas_p, lintegral_add_left hmeas_ent, hp_int]
    have hR :
        (∫⁻ α, (ENNReal.ofReal (p α * Real.log M) + ENNReal.ofReal M⁻¹) ∂μ) =
        ENNReal.ofReal (Real.log M) + 1 := by
      rw [lintegral_add_left hmeas_plog, lintegral_const]
      have hR1 :
          (∫⁻ α, ENNReal.ofReal (p α * Real.log M) ∂μ) = ENNReal.ofReal (Real.log M) := by
        have hmul : ∀ α, ENNReal.ofReal (p α * Real.log M) =
            ENNReal.ofReal (Real.log M) * ENNReal.ofReal (p α) := by
          intro α
          rw [mul_comm, ENNReal.ofReal_mul hlogM_nonneg]
        simp_rw [hmul]
        rw [lintegral_const_mul _ hmeas_p, hp_int, mul_one]
      have hR2 : ENNReal.ofReal M⁻¹ * μ Set.univ = 1 := by
        rw [← ENNReal.ofReal_toReal hfin]
        change ENNReal.ofReal M⁻¹ * ENNReal.ofReal M = 1
        rw [← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hM_pos)),
          inv_mul_cancel₀ (ne_of_gt hM_pos), ENNReal.ofReal_one]
      rw [hR1, hR2]
    rw [← hL, ← hR]
    exact lintegral_congr hpt
  have hsum :
      (∫⁻ α, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ) +
        (∫⁻ α, ENNReal.ofReal (gap α) ∂μ) =
      ENNReal.ofReal (Real.log M) := by
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hint_eq
  constructor
  · rw [← hsum]
    exact le_self_add
  · constructor
    · intro heq
      have hgap0 : (∫⁻ α, ENNReal.ofReal (gap α) ∂μ) = 0 := by
        rw [heq] at hsum
        have hne : ENNReal.ofReal (Real.log M) ≠ ⊤ := ENNReal.ofReal_ne_top
        exact (ENNReal.add_right_inj hne).mp (by simpa using hsum)
      have hae := (lintegral_eq_zero_iff hmeas_gap).mp hgap0
      filter_upwards [hae] with α hα
      have h0 : gap α ≤ 0 := ENNReal.ofReal_eq_zero.mp hα
      exact (hgap_zero_iff α).mp (le_antisymm h0 (hgap_nonneg α))
    · intro hae
      have hgap0 : (∫⁻ α, ENNReal.ofReal (gap α) ∂μ) = 0 := by
        rw [lintegral_eq_zero_iff hmeas_gap]
        filter_upwards [hae] with α hα
        rw [(hgap_zero_iff α).mpr hα, ENNReal.ofReal_zero]; rfl
      rw [hgap0, add_zero] at hsum
      exact hsum

private lemma bd99_tsum_indicator_half_pow (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let k : ENNReal := ∑' n : ℕ, if t ≤ (1 / 2 : ℝ) ^ (n + 1) then (1 : ENNReal) else 0
    ENNReal.ofReal (Real.log 2) * (ENNReal.ofReal t * k) ≤ ENNReal.ofReal (-t * Real.log t) ∧
    ENNReal.ofReal (-t * Real.log t) ≤
      ENNReal.ofReal (Real.log 2) * (ENNReal.ofReal t * k + ENNReal.ofReal t) := by
  intro k
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set m : ℕ := Nat.floor (-Real.log t / Real.log 2)
  have hnonneg : 0 ≤ -Real.log t / Real.log 2 :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (le_of_lt ht0) ht1)) (le_of_lt hlog2_pos)
  have hm_le : (m : ℝ) ≤ -Real.log t / Real.log 2 := Nat.floor_le hnonneg
  have hlt_m1 : -Real.log t / Real.log 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_log_le : (m : ℝ) * Real.log 2 ≤ -Real.log t := (le_div_iff₀ hlog2_pos).mp hm_le
  have hlog_lt_m1 : -Real.log t < ((m : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hlt_m1
  have hiff : ∀ n : ℕ, t ≤ (1 / 2 : ℝ) ^ (n + 1) ↔ n < m := by
    intro n
    have hpow : (1 / 2 : ℝ) ^ (n + 1) = Real.exp (-(((n + 1 : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simp [one_div, inv_pow]
    rw [hpow, ← Real.log_le_log_iff ht0 (Real.exp_pos _), Real.log_exp]
    constructor
    · intro h
      have h1 : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ -Real.log t := by linarith
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ -Real.log t / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr h1
      have h3 : n + 1 ≤ m := Nat.le_floor h2
      omega
    · intro h
      have h1 : (n + 1 : ℕ) ≤ m := h
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1
      have h3 : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ (m : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt hlog2_pos)
      linarith
  have hk_eq : k = (m : ENNReal) := by
    have hrew :
        (fun n : ℕ => if t ≤ (1 / 2 : ℝ) ^ (n + 1) then (1 : ENNReal) else 0) =
        (fun n : ℕ => if n ∈ Finset.range m then (1 : ENNReal) else 0) := by
      funext n
      simp only [Finset.mem_range, hiff n]
    change (∑' n : ℕ, if t ≤ (1 / 2 : ℝ) ^ (n + 1) then (1 : ENNReal) else 0) = (m : ENNReal)
    rw [hrew, tsum_eq_sum (s := Finset.range m) (fun n hn => by simp [hn])]
    trans (∑ _n ∈ Finset.range m, (1 : ENNReal))
    · apply Finset.sum_congr rfl
      intro n hn
      simp [hn]
    · simp
  rw [hk_eq]
  have hcast : (m : ENNReal) = ENNReal.ofReal (m : ℝ) := by simp
  rw [hcast]
  constructor
  · rw [← ENNReal.ofReal_mul (le_of_lt ht0),
      ← ENNReal.ofReal_mul (le_of_lt hlog2_pos)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := mul_le_mul_of_nonneg_left hm_log_le (le_of_lt ht0)
    linarith
  · rw [← ENNReal.ofReal_mul (le_of_lt ht0),
      ← ENNReal.ofReal_add (mul_nonneg (le_of_lt ht0) (Nat.cast_nonneg m)) (le_of_lt ht0),
      ← ENNReal.ofReal_mul (le_of_lt hlog2_pos)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hlog_lt_m1) (le_of_lt ht0)
    linarith

private lemma bd99_entropy_top_iff_tailMass_top {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → ℝ)
    (hp_meas : Measurable p)
    (hp_pos : ∀ α, 0 < p α)
    (hp_le : ∀ α, p α ≤ 1)
    (hp_int : (∫⁻ α, ENNReal.ofReal (p α) ∂μ) = 1) :
    (∫⁻ α, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ) = ⊤ ↔
      (∑' n : ℕ,
        ∫⁻ α in {α : X | p α ≤ (1 / 2 : ℝ) ^ (n + 1)}, ENNReal.ofReal (p α) ∂μ) = ⊤ := by
  set E : ENNReal := ∫⁻ α, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ
  set T : ENNReal :=
    ∑' n : ℕ, ∫⁻ α in {α : X | p α ≤ (1 / 2 : ℝ) ^ (n + 1)}, ENNReal.ofReal (p α) ∂μ
  have hmeas_p : Measurable (fun α => ENNReal.ofReal (p α)) :=
    ENNReal.measurable_ofReal.comp hp_meas
  have hT_eq :
      T = ∫⁻ α,
        ENNReal.ofReal (p α) *
          (∑' n : ℕ, if p α ≤ (1 / 2 : ℝ) ^ (n + 1) then (1 : ENNReal) else 0) ∂μ := by
    have hstep1 :
        ∀ n : ℕ,
          (∫⁻ α in {α : X | p α ≤ (1 / 2 : ℝ) ^ (n + 1)}, ENNReal.ofReal (p α) ∂μ) =
          ∫⁻ α, Set.indicator {α : X | p α ≤ (1 / 2 : ℝ) ^ (n + 1)}
            (fun α => ENNReal.ofReal (p α)) α ∂μ := by
      intro n
      have hset : MeasurableSet {α : X | p α ≤ (1 / 2 : ℝ) ^ (n + 1)} :=
        measurableSet_le hp_meas measurable_const
      rw [lintegral_indicator hset]
    simp only [T, hstep1]
    rw [← lintegral_tsum]
    · apply lintegral_congr
      intro α
      rw [← ENNReal.tsum_mul_left]
      congr 1
      funext n
      by_cases h : p α ≤ (1 / 2 : ℝ) ^ (n + 1)
      · simp [Set.indicator]
      · simp [Set.indicator]
    · intro n
      have hset : MeasurableSet {α : X | p α ≤ (1 / 2 : ℝ) ^ (n + 1)} :=
        measurableSet_le hp_meas measurable_const
      exact (hmeas_p.indicator hset).aemeasurable
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_ne0 : ENNReal.ofReal (Real.log 2) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr hlog2_pos]
  have hc_neTop : ENNReal.ofReal (Real.log 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle1 : ENNReal.ofReal (Real.log 2) * T ≤ E := by
    rw [hT_eq, ← lintegral_const_mul' _ _ hc_neTop]
    apply lintegral_mono
    intro α
    exact (bd99_tsum_indicator_half_pow (p α) (hp_pos α) (hp_le α)).1
  have hle2 : E ≤ ENNReal.ofReal (Real.log 2) * (T + 1) := by
    have hRHS :
        ENNReal.ofReal (Real.log 2) * (T + 1) =
        ∫⁻ α, ENNReal.ofReal (Real.log 2) *
          (ENNReal.ofReal (p α) *
            (∑' n : ℕ, if p α ≤ (1 / 2 : ℝ) ^ (n + 1) then (1 : ENNReal) else 0) +
            ENNReal.ofReal (p α)) ∂μ := by
      rw [lintegral_const_mul' _ _ hc_neTop,
        lintegral_add_right _ hmeas_p, hp_int, ← hT_eq]
    rw [hRHS]
    apply lintegral_mono
    intro α
    exact (bd99_tsum_indicator_half_pow (p α) (hp_pos α) (hp_le α)).2
  constructor
  · intro hE
    by_contra hT
    have hfin : ENNReal.ofReal (Real.log 2) * (T + 1) ≠ ⊤ :=
      ENNReal.mul_ne_top hc_neTop (ENNReal.add_ne_top.mpr ⟨hT, ENNReal.one_ne_top⟩)
    rw [hE, top_le_iff] at hle2
    exact hfin hle2
  · intro hT
    rw [hT, ENNReal.mul_top hc_ne0, top_le_iff] at hle1
    exact hle1

private lemma bd99_coe_real_ne_zero {c : ℝ} (hc : c ≠ 0) : (c : Quaternion ℝ) ≠ 0 := by
  intro h0
  have hre := congrArg (fun q : Quaternion ℝ => q.re) h0
  exact hc (by simpa using hre)

theorem wishpool_solution : wishpool_target_prop := by
  intro Q _ _ _ inner Ω Δ _ _ μ ν τ ω hre hnonneg hdef hadd hsmul hsym hnorm
  intro hmeasτ hframeτ hmeasω hframeω hτ_le hω_le
  letI : MeasurableSpace (Quaternion ℝ) := borel (Quaternion ℝ)
  letI : BorelSpace (Quaternion ℝ) := ⟨rfl⟩
  have hmain :
      ∀ x : Q, x ≠ 0 →
        ((∀ α : Ω, inner (τ α) x ≠ 0) ∧ (∀ β : Δ, inner (ω β) x ≠ 0)) →
        let x0 : Q := (MulOpposite.op ((‖x‖⁻¹ : ℝ) : Quaternion ℝ)) • x
        let p : Ω → ℝ := fun α => ‖inner (τ α) x0‖ ^ 2
        let q : Δ → ℝ := fun β => ‖inner (ω β) x0‖ ^ 2
        let E : ENNReal :=
          (∫⁻ α : Ω, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ) +
          (∫⁻ β : Δ, ENNReal.ofReal (-(q β) * Real.log (q β)) ∂ν)
        let Tτ : ENNReal :=
          ∑' n : ℕ, ∫⁻ α in {α : Ω | p α ≤ (1 / 2 : ℝ) ^ (n + 1)}, ENNReal.ofReal (p α) ∂μ
        let Tω : ENNReal :=
          ∑' n : ℕ, ∫⁻ β in {β : Δ | q β ≤ (1 / 2 : ℝ) ^ (n + 1)}, ENNReal.ofReal (q β) ∂ν
        (((μ Set.univ ≠ ⊤ ∧ ν Set.univ ≠ ⊤ ∧
            E = ENNReal.ofReal (Real.log ((μ Set.univ).toReal * (ν Set.univ).toReal))) ∨
          ((μ Set.univ = ⊤ ∨ ν Set.univ = ⊤) ∧ E = ⊤)) ↔
         ((μ Set.univ ≠ ⊤ ∧ ν Set.univ ≠ ⊤ ∧
            (∀ᵐ α ∂μ, p α = (μ Set.univ).toReal⁻¹) ∧
            (∀ᵐ β ∂ν, q β = (ν Set.univ).toReal⁻¹)) ∨
          ((μ Set.univ = ⊤ ∨ ν Set.univ = ⊤) ∧ (Tτ = ⊤ ∨ Tω = ⊤)))) := by
    intro x hx hnz
    intro x0 p q E Tτ Tω
    have hx0_norm : ‖x0‖ = 1 :=
      bd99_norm_normalize inner hre hnonneg hsmul hsym hnorm hx
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hp_meas : Measurable p :=
      (continuous_norm.measurable.comp (hmeasτ x0)).pow_const 2
    have hq_meas : Measurable q :=
      (continuous_norm.measurable.comp (hmeasω x0)).pow_const 2
    have hp_pos : ∀ α, 0 < p α := by
      intro α
      have h1 : inner (τ α) x0 = inner (τ α) x * ((‖x‖⁻¹ : ℝ) : Quaternion ℝ) :=
        hsmul (τ α) x ((‖x‖⁻¹ : ℝ) : Quaternion ℝ)
      have hne : inner (τ α) x0 ≠ 0 := by
        rw [h1]
        exact mul_ne_zero (hnz.1 α) (bd99_coe_real_ne_zero (inv_ne_zero (ne_of_gt hnorm_pos)))
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hq_pos : ∀ β, 0 < q β := by
      intro β
      have h1 : inner (ω β) x0 = inner (ω β) x * ((‖x‖⁻¹ : ℝ) : Quaternion ℝ) :=
        hsmul (ω β) x ((‖x‖⁻¹ : ℝ) : Quaternion ℝ)
      have hne : inner (ω β) x0 ≠ 0 := by
        rw [h1]
        exact mul_ne_zero (hnz.2 β) (bd99_coe_real_ne_zero (inv_ne_zero (ne_of_gt hnorm_pos)))
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hp_le : ∀ α, p α ≤ 1 := by
      intro α
      have hcs := bd99_cauchy_schwarz inner hre hnonneg hadd hsmul hsym hnorm (τ α) x0
      rw [hx0_norm, mul_one] at hcs
      have hle1 : ‖inner (τ α) x0‖ ≤ 1 := le_trans hcs (hτ_le α)
      nlinarith [norm_nonneg (inner (τ α) x0)]
    have hq_le : ∀ β, q β ≤ 1 := by
      intro β
      have hcs := bd99_cauchy_schwarz inner hre hnonneg hadd hsmul hsym hnorm (ω β) x0
      rw [hx0_norm, mul_one] at hcs
      have hle1 : ‖inner (ω β) x0‖ ≤ 1 := le_trans hcs (hω_le β)
      nlinarith [norm_nonneg (inner (ω β) x0)]
    have hp_int : (∫⁻ α : Ω, ENNReal.ofReal (p α) ∂μ) = 1 := by
      simpa [p, hx0_norm] using hframeτ x0
    have hq_int : (∫⁻ β : Δ, ENNReal.ofReal (q β) ∂ν) = 1 := by
      simpa [q, hx0_norm] using hframeω x0
    by_cases hfin : μ Set.univ ≠ ⊤ ∧ ν Set.univ ≠ ⊤
    · rcases hfin with ⟨hfinμ, hfinν⟩
      have hnotinf : ¬ (μ Set.univ = ⊤ ∨ ν Set.univ = ⊤) := by
        rintro (h | h)
        · exact hfinμ h
        · exact hfinν h
      have hμ := bd99_finite_entropy_le_and_eq μ p hp_meas hp_pos hp_le hp_int hfinμ
      have hν := bd99_finite_entropy_le_and_eq ν q hq_meas hq_pos hq_le hq_int hfinν
      have hMμ_ge : 1 ≤ (μ Set.univ).toReal := by
        simpa using ENNReal.toReal_mono hfinμ (bd99_mass_ge_one μ p hp_le hp_int)
      have hMν_ge : 1 ≤ (ν Set.univ).toReal := by
        simpa using ENNReal.toReal_mono hfinν (bd99_mass_ge_one ν q hq_le hq_int)
      have hlog_mul :
          ENNReal.ofReal (Real.log ((μ Set.univ).toReal * (ν Set.univ).toReal)) =
          ENNReal.ofReal (Real.log (μ Set.univ).toReal) +
          ENNReal.ofReal (Real.log (ν Set.univ).toReal) := by
        rw [Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one hMμ_ge))
            (ne_of_gt (lt_of_lt_of_le zero_lt_one hMν_ge)),
          ENNReal.ofReal_add (Real.log_nonneg hMμ_ge) (Real.log_nonneg hMν_ge)]
      constructor
      · rintro (⟨_, _, hE⟩ | ⟨hinf, _⟩)
        · left
          refine ⟨hfinμ, hfinν, ?_⟩
          rw [hlog_mul] at hE
          have hE1 :
              (∫⁻ α : Ω, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ) =
                ENNReal.ofReal (Real.log (μ Set.univ).toReal) := by
            apply le_antisymm hμ.1
            by_contra hlt
            have hlt' := lt_of_not_ge hlt
            have hsum_lt :
                (∫⁻ α : Ω, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ) +
                  (∫⁻ β : Δ, ENNReal.ofReal (-(q β) * Real.log (q β)) ∂ν) <
                ENNReal.ofReal (Real.log (μ Set.univ).toReal) +
                  ENNReal.ofReal (Real.log (ν Set.univ).toReal) :=
              lt_of_le_of_lt (add_le_add_right hν.1 _)
                (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt')
            exact (ne_of_lt hsum_lt) hE
          have hE2 :
              (∫⁻ β : Δ, ENNReal.ofReal (-(q β) * Real.log (q β)) ∂ν) =
                ENNReal.ofReal (Real.log (ν Set.univ).toReal) := by
            apply le_antisymm hν.1
            by_contra hlt
            have hlt' := lt_of_not_ge hlt
            have hsum_lt :
                (∫⁻ α : Ω, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ) +
                  (∫⁻ β : Δ, ENNReal.ofReal (-(q β) * Real.log (q β)) ∂ν) <
                ENNReal.ofReal (Real.log (μ Set.univ).toReal) +
                  ENNReal.ofReal (Real.log (ν Set.univ).toReal) :=
              lt_of_le_of_lt (add_le_add_left hμ.1 _)
                (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hlt')
            exact (ne_of_lt hsum_lt) hE
          exact ⟨hμ.2.mp hE1, hν.2.mp hE2⟩
        · exact False.elim (hnotinf hinf)
      · rintro (⟨_, _, h1, h2⟩ | ⟨hinf, _⟩)
        · left
          refine ⟨hfinμ, hfinν, ?_⟩
          rw [hlog_mul]
          change (∫⁻ α : Ω, ENNReal.ofReal (-(p α) * Real.log (p α)) ∂μ) +
              (∫⁻ β : Δ, ENNReal.ofReal (-(q β) * Real.log (q β)) ∂ν) = _
          rw [hμ.2.mpr h1, hν.2.mpr h2]
        · exact False.elim (hnotinf hinf)
    · have hinf : μ Set.univ = ⊤ ∨ ν Set.univ = ⊤ := by
        by_contra h
        push Not at h
        exact hfin h
      have hnotfin : ¬ (μ Set.univ ≠ ⊤ ∧ ν Set.univ ≠ ⊤) := hfin
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨_, hEtop⟩)
        · exact False.elim (hnotfin ⟨h1, h2⟩)
        · right
          refine ⟨hinf, ?_⟩
          rcases ENNReal.add_eq_top.mp hEtop with hEτ | hEω
          · left
            exact (bd99_entropy_top_iff_tailMass_top μ p hp_meas hp_pos hp_le hp_int).mp hEτ
          · right
            exact (bd99_entropy_top_iff_tailMass_top ν q hq_meas hq_pos hq_le hq_int).mp hEω
      · rintro (⟨h1, h2, _⟩ | ⟨_, hTtop⟩)
        · exact False.elim (hnotfin ⟨h1, h2⟩)
        · right
          refine ⟨hinf, ?_⟩
          apply ENNReal.add_eq_top.mpr
          rcases hTtop with hTτ | hTω
          · left
            exact (bd99_entropy_top_iff_tailMass_top μ p hp_meas hp_pos hp_le hp_int).mpr hTτ
          · right
            exact (bd99_entropy_top_iff_tailMass_top ν q hq_meas hq_pos hq_le hq_int).mpr hTω
  refine ⟨?_, ?_⟩
  · intro x hx hnz
    exact hmain x hx hnz
  · constructor
    · rintro ⟨x, hx, hnz, hup⟩
      set x0 : Q := (MulOpposite.op ((‖x‖⁻¹ : ℝ) : Quaternion ℝ)) • x
      have hx0_norm : ‖x0‖ = 1 :=
        bd99_norm_normalize inner hre hnonneg hsmul hsym hnorm hx
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine ⟨(fun α => inner (τ α) x0, fun β => inner (ω β) x0), ⟨x0, rfl⟩, ?_, ?_, ?_⟩
      · simpa [hx0_norm] using hframeτ x0
      · constructor
        · intro α
          dsimp only
          have h1 : inner (τ α) x0 = inner (τ α) x * ((‖x‖⁻¹ : ℝ) : Quaternion ℝ) :=
            hsmul (τ α) x ((‖x‖⁻¹ : ℝ) : Quaternion ℝ)
          rw [h1]
          exact mul_ne_zero (hnz.1 α) (bd99_coe_real_ne_zero (inv_ne_zero (ne_of_gt hnorm_pos)))
        · intro β
          dsimp only
          have h1 : inner (ω β) x0 = inner (ω β) x * ((‖x‖⁻¹ : ℝ) : Quaternion ℝ) :=
            hsmul (ω β) x ((‖x‖⁻¹ : ℝ) : Quaternion ℝ)
          rw [h1]
          exact mul_ne_zero (hnz.2 β) (bd99_coe_real_ne_zero (inv_ne_zero (ne_of_gt hnorm_pos)))
      · exact (hmain x hx hnz).mp hup
    · rintro ⟨z, ⟨y, rfl⟩, hint1, hnz, hcrit⟩
      have hynorm2 : ENNReal.ofReal (‖y‖ ^ 2) = 1 := by
        rw [← hframeτ y]
        exact hint1
      have hynorm_sq : ‖y‖ ^ 2 = 1 := by
        have h := congrArg ENNReal.toReal hynorm2
        simpa [ENNReal.toReal_ofReal (sq_nonneg ‖y‖)] using h
      have hynorm : ‖y‖ = 1 := by
        nlinarith [norm_nonneg y]
      have hy_ne : y ≠ 0 := by
        intro hy0
        rw [hy0, norm_zero] at hynorm
        norm_num at hynorm
      have hnorm_y : (MulOpposite.op ((‖y‖⁻¹ : ℝ) : Quaternion ℝ)) • y = y := by
        rw [hynorm, inv_one]
        change (1 : (Quaternion ℝ)ᵐᵒᵖ) • y = y
        exact one_smul _ y
      refine ⟨y, hy_ne, hnz, ?_⟩
      have hcrit' := hcrit
      rw [← hnorm_y] at hcrit'
      exact (hmain y hy_ne hnz).mpr hcrit'
