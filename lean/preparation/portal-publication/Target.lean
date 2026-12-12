import Mathlib

open MeasureTheory
open scoped ENNReal Quaternion

universe u v w

def wishpool_target_prop : Prop :=
  ∀ (Q : Type u) (_ : NormedAddCommGroup Q) (_ : Module ℍᵐᵒᵖ Q)
    (_ : CompleteSpace Q) (inner : Q → Q → ℍ)
    (Ω : Type v) (Δ : Type w) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Δ)
    (μ : Measure Ω) (ν : Measure Δ) (τ : Ω → Q) (ω : Δ → Q),
    (∀ x : Q, inner x x = ((inner x x).re : ℍ)) →
    (∀ x : Q, 0 ≤ (inner x x).re) →
    (∀ x : Q, inner x x = 0 → x = 0) →
    (∀ x y z : Q, inner (x + y) z = inner x z + inner y z) →
    (∀ (x y : Q) (q : ℍ), inner x ((MulOpposite.op q) • y) = inner x y * q) →
    (∀ x y : Q, inner x y = star (inner y x)) →
    (∀ x : Q, ‖x‖ = Real.sqrt (inner x x).re) →
    letI : MeasurableSpace ℍ := borel ℍ
    (∀ x : Q, Measurable (fun α : Ω => inner (τ α) x)) →
    (∀ x : Q, (∫⁻ α : Ω, ENNReal.ofReal (‖inner (τ α) x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (‖x‖ ^ 2)) →
    (∀ x : Q, Measurable (fun β : Δ => inner (ω β) x)) →
    (∀ x : Q, (∫⁻ β : Δ, ENNReal.ofReal (‖inner (ω β) x‖ ^ 2) ∂ν) =
      ENNReal.ofReal (‖x‖ ^ 2)) →
    (∀ α : Ω, ‖τ α‖ ≤ 1) →
    (∀ β : Δ, ‖ω β‖ ≤ 1) →
    let SignalPair := (Ω → ℍ) × (Δ → ℍ)
    let coefficients : Q → SignalPair := fun x =>
      (fun α => inner (τ α) x, fun β => inner (ω β) x)
    let hasNonzeroCoefficients : SignalPair → Prop := fun z =>
      (∀ α : Ω, z.1 α ≠ 0) ∧ (∀ β : Δ, z.2 β ≠ 0)
    let normalize : Q → Q := fun x => (MulOpposite.op ((‖x‖⁻¹ : ℝ) : ℍ)) • x
    let massτ := μ Set.univ
    let massω := ν Set.univ
    let entropySum : SignalPair → ℝ≥0∞ := fun z =>
      (∫⁻ α : Ω, ENNReal.ofReal (-(‖z.1 α‖ ^ 2) * Real.log (‖z.1 α‖ ^ 2)) ∂μ) +
      (∫⁻ β : Δ, ENNReal.ofReal (-(‖z.2 β‖ ^ 2) * Real.log (‖z.2 β‖ ^ 2)) ∂ν)
    let upperEquality : SignalPair → Prop := fun z =>
      (massτ ≠ ⊤ ∧ massω ≠ ⊤ ∧
        entropySum z = ENNReal.ofReal (Real.log (massτ.toReal * massω.toReal))) ∨
      ((massτ = ⊤ ∨ massω = ⊤) ∧ entropySum z = ⊤)
    let tailMassτ : (Ω → ℝ) → ℝ≥0∞ := fun p =>
      tsum (fun n : ℕ =>
        lintegral (μ.restrict {α : Ω | p α ≤ (1 / 2 : ℝ) ^ (n + 1)})
          (fun α => ENNReal.ofReal (p α)))
    let tailMassω : (Δ → ℝ) → ℝ≥0∞ := fun q =>
      tsum (fun n : ℕ =>
        lintegral (ν.restrict {β : Δ | q β ≤ (1 / 2 : ℝ) ^ (n + 1)})
          (fun β => ENNReal.ofReal (q β)))
    let coefficientCriterion : SignalPair → Prop := fun z =>
      let p : Ω → ℝ := fun α => ‖z.1 α‖ ^ 2
      let q : Δ → ℝ := fun β => ‖z.2 β‖ ^ 2
      (massτ ≠ ⊤ ∧ massω ≠ ⊤ ∧
        (∀ᵐ α ∂μ, p α = massτ.toReal⁻¹) ∧ (∀ᵐ β ∂ν, q β = massω.toReal⁻¹)) ∨
      ((massτ = ⊤ ∨ massω = ⊤) ∧ (tailMassτ p = ⊤ ∨ tailMassω q = ⊤))
    (∀ x : Q, x ≠ 0 → hasNonzeroCoefficients (coefficients x) →
      (upperEquality (coefficients (normalize x)) ↔
        coefficientCriterion (coefficients (normalize x)))) ∧
    ((∃ x : Q, x ≠ 0 ∧ hasNonzeroCoefficients (coefficients x) ∧
        upperEquality (coefficients (normalize x))) ↔
      ∃ z ∈ Set.range coefficients,
        (∫⁻ α : Ω, ENNReal.ofReal (‖z.1 α‖ ^ 2) ∂μ) = 1 ∧
        hasNonzeroCoefficients z ∧ coefficientCriterion z)
