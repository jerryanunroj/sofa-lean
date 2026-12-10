import SofaProof.Acute.Width
import SofaProof.Acute.FiveWidth

/-!
# Proposition 10.3.1: the width condition

**Proposition 10.3.1 (The width condition).** Let `χ = θ − φ`.
(a) If a θ-cap `K` violates (W), then `|K| ≤ (2 + cos χ)/sin χ`.
(b) Hence every θ-cap with `|K| ≥ H(θ)` satisfies (W), provided
  `H(θ) > (2 + cos χ)/sin χ`.                                                     (W-bal)
(c) For the five-phase cap of Definition 10.2.3, `a(φ) + b(θ − φ) = ℓ_bot sin χ`, where
`ℓ_bot = 2c/s + (2/s) ∫₀^θ f(t) cos t dt` is the length of its bottom edge. So it satisfies (W)
iff `∫₀^θ f(t) cos t dt > s cot(χ/2) − c`.                                          (W-G)

Conventions: `0 < θ ≤ π/2`, `0 < φ < θ/2` (Section 10.3), a θ-cap is `Acute.IsCapθ θ θ K`,
(W) is `Acute.WidthCond θ φ K`, `H(θ)` is `Acute.hammersleyH θ`. Part (a) is `Acute.prop1031a`.

For (c), the five-phase cap of Definition 10.2.3 is `Acute.fiveCap θ φ ψ lam` at constants
satisfying `FivePhaseSpec θ φ ψ lam` (the cuts `0 < φ < ψ < θ/2`, the arm bounds and the matching
equation (10.3)), in the frame of `FiveSofa.cap`, where the outer corner is
`y(0) = (tan(θ/2), 1)` (`FiveSofa.Y1_zero`, `FiveSofa.Y2_zero`), i.e. the paper's normalization
`y(0) = (0, 1)` translated by `(tan(θ/2), 0)`. The length `ℓ_bot`, the sum `a(φ) + b(θ − φ)` and (W)
are invariant under this translation; only the endpoint abscissas `c_β(θ)₁`, `c_α(0)₁` shift by
`tan(θ/2)`. The matching equation is not needed: `Paper/Ch10_P1031G.lean` (`prop1031cG`,
`prop1031cG_cuts`, `prop1031cG_lamOf`) proves (c) for every five-phase cap (cuts and continuity
only). `f = fivePhaseArm θ φ ψ lam`. The bottom edge is
the floor slice `K ∩ {y = 0}`, which we identify as the segment from `c_β(θ)` to `c_α(0)`
(`prop1031c_bottom`); its length is `c_α(0)₁ − c_β(θ)₁ = ℓ_bot` (`prop1031c_length`). We write
`cot(χ/2) = cos(χ/2)/sin(χ/2)`.

## Proof (as printed)

(b) follows from (a). (c) In phase I the α-contact stays at the right end of the bottom edge,
and by reflection the β-contact stays at the left end during phase V. Projecting these floor
points onto the cut normals gives `a(φ) + b(χ) = (c_α(0) − c_β(θ))₁ sin χ = ℓ_bot sin χ`
(`FiveSofa.RA.Setup.width_sum`). Now (W) reads `ℓ_bot > 2 cot(χ/2)`, giving (W-G).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.FiveSofa FivePhase
open scoped RealInnerProductSpace

/-- **Proposition 10.3.1 (a)** (`Acute.prop1031a`). -/
theorem prop1031a' {θ φ : ℝ} {K : Set ℝ²} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ)
    (hφ : φ < θ / 2) (hK : IsCapθ θ θ K) (hW : ¬ WidthCond θ φ K) :
    (volume K).toReal ≤ (2 + cos (θ - φ)) / sin (θ - φ) :=
  prop1031a θ φ K hθ0 hθ1 hφ0 hφ hK hW

/-- **Proposition 10.3.1 (b)**: under (W-bal), every θ-cap with `|K| ≥ H(θ)` satisfies (W). -/
theorem prop1031b {θ φ : ℝ} {K : Set ℝ²} (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ)
    (hφ : φ < θ / 2) (hbal : (2 + cos (θ - φ)) / sin (θ - φ) < hammersleyH θ)
    (hK : IsCapθ θ θ K) (hA : hammersleyH θ ≤ (volume K).toReal) : WidthCond θ φ K := by
  by_contra hW
  have := prop1031a θ φ K hθ0 hθ1 hφ0 hφ hK hW
  linarith

/-- `ℓ_bot = 2c/s + (2/s) ∫₀^θ f cos`, the length of the bottom edge of the five-phase cap. -/
def prop1031Lbot (θ φ ψ lam : ℝ) : ℝ :=
  2 * cos θ / sin θ + 2 / sin θ * ∫ t in (0 : ℝ)..θ, fivePhaseArm θ φ ψ lam t * cos t

section Five

variable {θ φ ψ lam : ℝ} (S : FiveSofa.RA.Setup θ φ ψ lam)
include S

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-- The floor slice of the five-phase cap is the segment from `c_β(θ)` to `c_α(0)`. -/
theorem prop1031c_bottom {x : ℝ} :
    InCap θ 𝔣 x 0 ↔ x ∈ Icc (Cb1 θ 𝔣 θ) (Ca1 θ 𝔣 0) := by
  rw [S.inCap_iff_of_lt_one ⟨le_rfl, zero_lt_one⟩]
  obtain ⟨hmem, he⟩ := S.σa_spec (y := 0) ⟨le_rfl, zero_le_one⟩
  have hφmem : φ ∈ Icc φ θ := ⟨le_rfl, S.φθ⟩
  have hσ : RA.Setup.σa θ φ ψ lam 0 = φ :=
    S.Ca2_strictMonoOn.injOn hmem hφmem (by rw [he, S.Ca2_phi])
  have hR : RA.Setup.Rk θ φ ψ lam 0 = Ca1 θ 𝔣 0 := by
    rw [RA.Setup.Rk, hσ, (S.Ca_const ⟨S.φpos.le, le_rfl⟩).1]
  have hL : Mid θ 𝔣 - Ca1 θ 𝔣 0 = Cb1 θ 𝔣 θ := by
    rw [Cb1_eq S.hf θ, sub_self]
  rw [hR, hL]

/-- The bottom edge `{p ∈ K : p₂ = 0}` of the five-phase cap, as a set. -/
theorem prop1031c_bottom_set :
    {p ∈ fiveCap θ φ ψ lam | p 1 = 0} =
      {p : ℝ² | p 1 = 0 ∧ Cb1 θ 𝔣 θ ≤ p 0 ∧ p 0 ≤ Ca1 θ 𝔣 0} := by
  ext p
  simp only [fiveCap, FiveSofa.cap, mem_ofPred_eq]
  constructor
  · rintro ⟨hc, h0⟩
    rw [h0] at hc
    exact ⟨h0, ((prop1031c_bottom S).1 hc).1, ((prop1031c_bottom S).1 hc).2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, h0⟩
    rw [h0]
    exact (prop1031c_bottom S).2 ⟨h1, h2⟩

/-- The length of the bottom edge: `c_α(0)₁ − c_β(θ)₁ = ℓ_bot`. -/
theorem prop1031c_length : Ca1 θ 𝔣 0 - Cb1 θ 𝔣 θ = prop1031Lbot θ φ ψ lam := by
  have hY := S.Y1_self_sub_zero
  rw [Y1_zero] at hY
  have hC0 : Ca1 θ 𝔣 0 = tan (θ / 2) + cos θ / sin θ := by
    simp only [Ca1, Y1_zero, sub_zero, S.arm_zero]; ring
  rw [Cb1_eq S.hf θ, sub_self]
  simp only [Mid, Y1_zero]
  have e : Y1 θ 𝔣 θ = tan (θ / 2) - 2 / sin θ * ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t := by
    linarith
  rw [hC0, prop1031Lbot, e]
  ring

/-- **Proposition 10.3.1 (c)**, the identity: `a(φ) + b(θ − φ) = ℓ_bot sin χ`. -/
theorem prop1031c_sum :
    supportFn (fiveCap θ φ ψ lam) (al θ φ) + supportFn (fiveCap θ φ ψ lam) (be (θ - φ)) =
      prop1031Lbot θ φ ψ lam * sin (θ - φ) := by
  rw [S.width_sum, prop1031Lbot]
  ring

/-- **Proposition 10.3.1 (c)**, (W-G): the five-phase cap satisfies (W) iff
`∫₀^θ f cos > s cot(χ/2) − c`. -/
theorem prop1031c_iff :
    WidthCond θ φ (fiveCap θ φ ψ lam) ↔
      sin θ * (cos ((θ - φ) / 2) / sin ((θ - φ) / 2)) - cos θ <
        ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t := by
  have hs := S.hs
  have hχ0 : 0 < θ - φ := by linarith [S.φ_lt_θφ, S.φpos]
  have hχ1 : θ - φ < π := by linarith [S.φpos, S.h1, pi_pos]
  have hsχ2 : 0 < sin ((θ - φ) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcχ2 : 0 < cos ((θ - φ) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  -- `(1 + cos χ)/sin χ = cot(χ/2)`
  have hsχ : sin (θ - φ) = 2 * sin ((θ - φ) / 2) * cos ((θ - φ) / 2) := by
    rw [← sin_two_mul]; ring_nf
  have hcχ : 1 + cos (θ - φ) = 2 * cos ((θ - φ) / 2) ^ 2 := by
    have := cos_sq ((θ - φ) / 2)
    rw [show 2 * ((θ - φ) / 2) = θ - φ by ring] at this
    linarith
  unfold WidthCond
  rw [S.width_sum]
  set I := ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t
  set c2 := cos ((θ - φ) / 2)
  set s2 := sin ((θ - φ) / 2)
  rw [hsχ, show 2 + 2 * cos (θ - φ) = 2 * (1 + cos (θ - φ)) by ring, hcχ]
  have h1 : 2 * (2 * c2 ^ 2) < 2 / sin θ * (cos θ + I) * (2 * s2 * c2) ↔
      sin θ * c2 < (cos θ + I) * s2 := by
    rw [show 2 / sin θ * (cos θ + I) * (2 * s2 * c2) = 4 * c2 * ((cos θ + I) * s2) / sin θ by
      ring, lt_div_iff₀ hs]
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      nlinarith [mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℝ) ≤ 4 * c2)]
    · intro h
      nlinarith [mul_lt_mul_of_pos_left h (by linarith : (0 : ℝ) < 4 * c2)]
  have h2 : sin θ * (c2 / s2) - cos θ < I ↔ sin θ * c2 < (cos θ + I) * s2 := by
    rw [sub_lt_iff_lt_add, mul_div_assoc', div_lt_iff₀ hsχ2]
    constructor <;> intro h <;> linarith
  rw [h1, h2]

/-- **Proposition 10.3.1 (c)**, all claims. -/
theorem prop1031c :
    {p ∈ fiveCap θ φ ψ lam | p 1 = 0} =
        {p : ℝ² | p 1 = 0 ∧ Cb1 θ 𝔣 θ ≤ p 0 ∧ p 0 ≤ Ca1 θ 𝔣 0} ∧
      Ca1 θ 𝔣 0 - Cb1 θ 𝔣 θ = prop1031Lbot θ φ ψ lam ∧
      supportFn (fiveCap θ φ ψ lam) (al θ φ) + supportFn (fiveCap θ φ ψ lam) (be (θ - φ)) =
        prop1031Lbot θ φ ψ lam * sin (θ - φ) ∧
      (WidthCond θ φ (fiveCap θ φ ψ lam) ↔
        sin θ * (cos ((θ - φ) / 2) / sin ((θ - φ) / 2)) - cos θ <
          ∫ t in (0 : ℝ)..θ, 𝔣 t * cos t) :=
  ⟨(prop1031c_bottom_set S), (prop1031c_length S), (prop1031c_sum S), (prop1031c_iff S)⟩

end Five

end AngledSofa.Paper
