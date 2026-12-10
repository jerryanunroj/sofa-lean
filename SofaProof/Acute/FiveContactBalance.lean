import SofaProof.Acute.FiveTails

/-!
# Contact lengths and balance for the five-phase triple (proof of Theorem 10.4.1)

`fiveContactBalance_of : FiveTails → FiveContactBalance`: from the tail identification of
(S3) (`FiveTails`), the five-phase triple `(K, B_K, D_K)` satisfies the hypotheses of
Corollary 9.6.6 ("Contact lengths" and "Balance" in the proof of Theorem 10.4.1).

* The joins are those of `FiveTails`, with `q_K = q` on `[0, θ]` (`innerC_fiveCap`).
* No end atoms: (I1) of the injectivity condition (`FiveInjCond.lean`), since
  `f(0) = g(θ) = 1/s`.
* Balance: `σ^α_K = ρ_α dt` on `(0, θ)` (`sigAl_fiveCap`), `G = (g − τ)/s > 0`, and the table
  of Definition 10.2.1 gives `ρ_α = G 𝟙_I + (1 − ρ_α) 𝟙_{(θ−ψ, θ)}` off the phase boundaries
  (`phase_table`). The `β` side is the mirror image.
* `a + p = 1` and `b + r = 1` on the tails: `contactB_of`, `contactD_of`.
-/

noncomputable section

namespace AngledSofa

open Real Set Sofa MeasureTheory Filter Topology FivePhase
open scoped RealInnerProductSpace ENNReal

namespace FiveSofa

namespace RA

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

local notation "𝒦" => Acute.fiveCap θ φ ψ lam

/-- **The phase table** of Definition 10.2.1, as used in "Balance":
`ρ_α 𝟙_{(0,θ)} = G 𝟙_I + (1 − ρ_α) 𝟙_{(θ−ψ, θ)}` off the phase boundaries. -/
theorem phase_table {s : ℝ} (hs : s ∉ breaks θ φ ψ) :
    (Ioo 0 θ).indicator (fun t => ENNReal.ofReal (rhoA θ φ ψ lam t)) s =
      (Icc φ (θ - φ)).indicator (fun t => ENNReal.ofReal (Ga θ 𝔣 t)) s +
        (Ioo (θ - ψ) θ).indicator (fun t => ENNReal.ofReal (1 - rhoA θ φ ψ lam t)) s := by
  simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  have := S.φpos
  have := S.φ_lt_θψ
  have := S.θψ_lt_θφ
  simp only [indicator_apply, mem_Ioo, mem_Icc]
  rcases lt_or_gt_of_ne h1 with a | a
  · rw [if_neg (show ¬(φ ≤ s ∧ s ≤ θ - φ) from fun h => by linarith [h.1]),
      if_neg (show ¬(θ - ψ < s ∧ s < θ) from fun h => by linarith [h.1]), add_zero]
    by_cases h0 : 0 < s ∧ s < θ
    · rw [if_pos h0, rhoA, if_pos a.le, ENNReal.ofReal_zero]
    · rw [if_neg h0]
  rcases lt_or_gt_of_ne h2 with b | b
  · rw [if_pos (show 0 < s ∧ s < θ from ⟨by linarith, by linarith⟩),
      if_pos (show φ ≤ s ∧ s ≤ θ - φ from ⟨a.le, by linarith⟩),
      if_neg (show ¬(θ - ψ < s ∧ s < θ) from fun h => by linarith [h.1]),
      S.rhoA_of_mid a b.le, add_zero]
  rcases lt_or_gt_of_ne h3 with c | c
  · have hG := S.Ga_nonneg (t := s) ⟨by linarith, by linarith⟩
    have hle := S.rhoA_le_one (x := s) ⟨b.le, by linarith⟩
    rw [S.rhoA_of_IV b c.le] at hle
    rw [if_pos (show 0 < s ∧ s < θ from ⟨by linarith, by linarith⟩),
      if_pos (show φ ≤ s ∧ s ≤ θ - φ from ⟨a.le, c.le⟩),
      if_pos (show θ - ψ < s ∧ s < θ from ⟨b, by linarith⟩),
      S.rhoA_of_IV b c.le, ← ENNReal.ofReal_add hG (by linarith)]
    congr 1; ring
  by_cases hθ : s < θ
  · rw [if_pos (show 0 < s ∧ s < θ from ⟨by linarith, hθ⟩),
      if_neg (show ¬(φ ≤ s ∧ s ≤ θ - φ) from fun h => by linarith [h.2]),
      if_pos (show θ - ψ < s ∧ s < θ from ⟨by linarith, hθ⟩), S.rhoA_of_V c, zero_add]
    norm_num
  · rw [if_neg (show ¬(0 < s ∧ s < θ) from fun h => hθ h.2),
      if_neg (show ¬(φ ≤ s ∧ s ≤ θ - φ) from fun h => by linarith [h.2]),
      if_neg (show ¬(θ - ψ < s ∧ s < θ) from fun h => hθ h.2), add_zero]

/-- The mirror image of the phase table, for the `β`-wall. -/
theorem phase_table_mirror {t : ℝ} (ht : t ∉ (fun b => θ - b) '' breaks θ φ ψ) :
    (Ioo 0 θ).indicator (fun t => ENNReal.ofReal (rhoA θ φ ψ lam (θ - t))) t =
      (Icc φ (θ - φ)).indicator (fun t => ENNReal.ofReal (Fa θ 𝔣 t)) t +
        (Ioo 0 ψ).indicator (fun t => ENNReal.ofReal (1 - rhoA θ φ ψ lam (θ - t))) t := by
  have hb : θ - t ∉ breaks θ φ ψ := fun h => ht ⟨θ - t, h, sub_sub_cancel θ t⟩
  have h := S.phase_table hb
  have i1 : (0 < θ - t ∧ θ - t < θ) ↔ (0 < t ∧ t < θ) := by
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have i2 : (φ ≤ θ - t ∧ θ - t ≤ θ - φ) ↔ (φ ≤ t ∧ t ≤ θ - φ) := by
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have i3 : (θ - ψ < θ - t ∧ θ - t < θ) ↔ (0 < t ∧ t < ψ) := by
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have e : Ga θ 𝔣 (θ - t) = Fa θ 𝔣 t := by rw [Ga_eq, sub_sub_cancel]
  simp only [indicator_apply, mem_Ioo, mem_Icc, i1, i2, i3, e] at h ⊢
  exact h

/-- `G = (g⁺ − τ)/s` is the five-phase `G` on `(0, θ]`. -/
theorem capArmG_eq {t : ℝ} (ht : t ∈ Ioc 0 θ) : Acute.capArmG θ 𝒦 t = Ga θ 𝔣 t := by
  rw [Acute.capArmG, S.armGp_eq_arm ht]; rfl

/-- `F = (f⁺ − τ)/s` is the five-phase `F` on `[0, θ)`. -/
theorem capArmF_eq {t : ℝ} (ht : t ∈ Ico 0 θ) : Acute.capArmF θ 𝒦 t = Fa θ 𝔣 t := by
  rw [Acute.capArmF, S.armFp_eq_arm ht]; rfl

theorem mem_I_Ioc {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) : t ∈ Ioc 0 θ :=
  ⟨by linarith [ht.1, S.φpos], by linarith [ht.2, S.φpos]⟩

theorem mem_I_Ico {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) : t ∈ Ico 0 θ :=
  ⟨by linarith [ht.1, S.φpos], by linarith [ht.2, S.φpos]⟩

/-- **Balance on the `α`-wall**: `σ^α_K = G 𝟙_I dt + σ̆_B` on `(0, θ)` (with `G > 0`). -/
theorem balance_al_of (T : Acute.FiveTailData θ φ ψ lam) :
    Acute.sigAl θ 𝒦 + Acute.coreDens θ φ (fun t => -Acute.capArmG θ 𝒦 t) =
      Acute.coreDens θ φ (Acute.capArmG θ 𝒦) + Acute.brSigB θ φ (Acute.Bcut θ φ 𝒦) := by
  have hneg : Acute.coreDens θ φ (fun t => -Acute.capArmG θ 𝒦 t) = 0 := by
    unfold Acute.coreDens
    rw [← withDensity_zero (μ := volume.restrict (Icc φ (θ - φ)))]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [S.capArmG_eq (S.mem_I_Ioc ht), Pi.zero_apply]
    exact ENNReal.ofReal_eq_zero.2 (by linarith [S.Ga_nonneg (Ioc_subset_Icc_self (S.mem_I_Ioc ht))])
  have hpos : Acute.coreDens θ φ (Acute.capArmG θ 𝒦) =
      (volume.restrict (Icc φ (θ - φ))).withDensity (fun t => ENNReal.ofReal (Ga θ 𝔣 t)) := by
    unfold Acute.coreDens
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [S.capArmG_eq (S.mem_I_Ioc ht)]
  have hmG : Measurable fun t => ENNReal.ofReal (Ga θ 𝔣 t) :=
    ENNReal.measurable_ofReal.comp (continuous_Ga (θ := θ) S.hf).measurable
  have hmB : Measurable fun t => ENNReal.ofReal (1 - rhoA θ φ ψ lam t) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub S.measurable_rhoA)
  rw [hneg, add_zero, hpos, T.sigB, S.sigAl_fiveCap, ← withDensity_indicator measurableSet_Ioo,
    ← withDensity_indicator measurableSet_Icc, ← withDensity_indicator measurableSet_Ioo,
    ← withDensity_add_left (hmG.indicator measurableSet_Icc)]
  refine withDensity_congr_ae ?_
  have hN : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ breaks θ φ ψ := by
    rw [ae_iff]; simp only [not_not, ofPred_mem_eq]; exact (breaks_countable θ φ ψ).measure_zero volume
  filter_upwards [hN] with s hs
  rw [Pi.add_apply]
  exact S.phase_table hs

/-- **Balance on the `β`-wall**: `σ^β_K = F 𝟙_I dt + σ̆_D` on `(0, θ)` (with `F > 0`). -/
theorem balance_be_of (T : Acute.FiveTailData θ φ ψ lam) :
    Acute.sigBe θ 𝒦 + Acute.coreDens θ φ (fun t => -Acute.capArmF θ 𝒦 t) =
      Acute.coreDens θ φ (Acute.capArmF θ 𝒦) + Acute.brSigD θ φ (Acute.Dcut θ φ 𝒦) := by
  have hneg : Acute.coreDens θ φ (fun t => -Acute.capArmF θ 𝒦 t) = 0 := by
    unfold Acute.coreDens
    rw [← withDensity_zero (μ := volume.restrict (Icc φ (θ - φ)))]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [S.capArmF_eq (S.mem_I_Ico ht), Pi.zero_apply]
    exact ENNReal.ofReal_eq_zero.2 (by linarith [S.Fa_nonneg (Ico_subset_Icc_self (S.mem_I_Ico ht))])
  have hpos : Acute.coreDens θ φ (Acute.capArmF θ 𝒦) =
      (volume.restrict (Icc φ (θ - φ))).withDensity (fun t => ENNReal.ofReal (Fa θ 𝔣 t)) := by
    unfold Acute.coreDens
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [S.capArmF_eq (S.mem_I_Ico ht)]
  have hmF : Measurable fun t => ENNReal.ofReal (Fa θ 𝔣 t) :=
    ENNReal.measurable_ofReal.comp (continuous_Fa (θ := θ) S.hf).measurable
  rw [hneg, add_zero, hpos, T.sigD, S.sigBe_fiveCap, ← withDensity_indicator measurableSet_Ioo,
    ← withDensity_indicator measurableSet_Icc, ← withDensity_indicator measurableSet_Ioo,
    ← withDensity_add_left (hmF.indicator measurableSet_Icc)]
  refine withDensity_congr_ae ?_
  have hN : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (fun b => θ - b) '' breaks θ φ ψ := by
    rw [ae_iff]; simp only [not_not, ofPred_mem_eq]; exact S.countable_mbreaks.measure_zero volume
  filter_upwards [hN] with s hs
  rw [Pi.add_apply]
  exact S.phase_table_mirror hs

/-- **"Contact lengths" and "Balance"** in the proof of Theorem 10.4.1, from the tail data. -/
theorem contactBalance_of (T : Acute.FiveTailData θ φ ψ lam) :
    Acute.ContactBalance θ φ 𝒦 (Acute.Bcut θ φ 𝒦) (Acute.Dcut θ φ 𝒦) where
  joinB := by rw [T.joinB, S.innerC_fiveCap S.mem_φ]
  joinD := by
    rw [T.joinD, S.innerC_fiveCap ⟨by linarith [S.φ_lt_θφ, S.φpos], by linarith [S.φpos]⟩]
  noAtom_left := S.noAtoms _ (Or.inl ⟨le_rfl, by simp only [Acute.al]; linarith [S.h0]⟩)
  noAtom_right := S.noAtoms _ (Or.inr ⟨by simp only [Acute.be]; linarith [S.h0], le_rfl⟩)
  balance_al := S.balance_al_of T
  balance_be := S.balance_be_of T
  contactB := S.contactB_of T
  contactD := S.contactD_of T

end Setup

end RA

end FiveSofa

namespace Acute

/-- **"Contact lengths" and "Balance"** in the proof of Theorem 10.4.1: the tail
identification of (S3) gives the hypotheses of Corollary 9.6.6 for `(K, B_K, D_K)`. -/
theorem fiveContactBalance_of (hT : FiveTails) : FiveContactBalance :=
  fun θ hθ h1 φ ψ lam hs =>
    (⟨φStar_pos'.trans hθ, h1, hs⟩ : FiveSofa.RA.Setup θ φ ψ lam).contactBalance_of
      (hT θ hθ h1 φ ψ lam hs)

end Acute

end AngledSofa
