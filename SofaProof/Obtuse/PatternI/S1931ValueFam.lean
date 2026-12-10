import SofaProof.Obtuse.PatternI.S1931Value
import SofaProof.Obtuse.PatternI.S1931TailsFam

/-!
# `RefValue` for the obtuse family (Lemma 19.3.3(c), Section 19.3.1)

The two slice formulas that `TailD.refValue` needs:

* the cap: the slice of `K* = K_S` at height `y ∈ (0, 1)` is `[ℓ(y), M − ℓ(y)]`, where `ℓ` is the
  left outer arc `c_β` (Lemma 13.3.2: `SliceHyp.inCap_iff`, `ThreeSofa.Hyp.cap_iff`), so by
  Cavalieri's principle `|K*| = 2 ∫_0^1 (M/2 − ℓ(y)) dy = 2C` (`volume_cap_five`,
  `volume_cap_three`);
* the sofa: `|G_θ| = 2C − 2N` is the slice computation of the area (13.4) in
  Proposition 13.3.5 (`SliceHyp.volume_eq`, `SliceHyp.area_identity`;
  `ThreeSofa.Hyp.volume_eq`, `ThreeSofa.Hyp.slice_identity`).

`refValue_holds` is the field `refValue` of the reference triple.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.FiveSofa (InCap Q1 Q2 Mid Fa Ga ED1 ED2 Cb1)
open scoped RealInnerProductSpace

/-- Cavalieri's principle for a set whose horizontal slices are centered intervals. -/
theorem volume_toReal_of_slices {A : Set ℝ²} (hA : MeasurableSet A) {L : ℝ → ℝ} {c : ℝ}
    (hL : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ x, (!₂[x, y] : ℝ²) ∈ A ↔ L y ≤ x ∧ x ≤ 2 * c - L y)
    (hout : ∀ y ∉ Icc (0 : ℝ) 1, ∀ x, (!₂[x, y] : ℝ²) ∉ A)
    (hle : ∀ y ∈ Ioo (0 : ℝ) 1, L y ≤ c) (hi : IntegrableOn (fun y => c - L y) (Icc 0 1)) :
    (volume A).toReal = 2 * ∫ y in Icc (0 : ℝ) 1, (c - L y) := by
  have hae : (fun y => volume {x : ℝ | !₂[x, y] ∈ A}) =ᵐ[volume]
      (Ioo (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (2 * (c - L y))) := by
    filter_upwards [ObtuseMono.ae_ne_real 0, ObtuseMono.ae_ne_real 1] with y hy0 hy1
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hy]
      have e : {x : ℝ | !₂[x, y] ∈ A} = Icc (L y) (2 * c - L y) := by
        ext x; simp only [mem_ofPred_eq, mem_Icc, hL y hy x]
      rw [e, Real.volume_Icc]
      congr 1; ring
    · rw [indicator_of_notMem hy]
      have hy' : y ∉ Icc (0 : ℝ) 1 := fun h =>
        hy ⟨lt_of_le_of_ne h.1 (Ne.symm hy0), lt_of_le_of_ne h.2 hy1⟩
      have : {x : ℝ | !₂[x, y] ∈ A} = ∅ :=
        eq_empty_of_forall_notMem fun x hx => hout y hy' x hx
      rw [this, measure_empty]
  have hi2 : IntegrableOn (fun y => 2 * (c - L y)) (Ioo 0 1) :=
    (hi.mono_set Ioo_subset_Icc_self).const_mul 2
  have hnn : ∀ᵐ y ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ 2 * (c - L y) :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun y hy => by
      linarith [hle y hy])
  rw [OnePhase.volume_eq_lintegral_horiz hA, lintegral_congr_ae hae,
    lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hi2 hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_const_mul,
    integral_Icc_eq_integral_Ioo]

/-! ## The five-phase range -/

section Five

variable (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity) {θ : ℝ}

/-- `|K*| = 2 ∫_0^χ ρ_β sin t (M/2 − c_{β,1}) dt` on the five-phase range. -/
theorem volume_cap_five {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ}
    (S : ObtuseMono.SliceHyp θ f φ ψ a b B) :
    (volume (capOf θ (sofaOfArm θ f))).toReal =
      2 * ∫ t in (0 : ℝ)..(θ - φ), ObtuseMono.rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t) := by
  have A := S.armFacts
  obtain ⟨hci, hcv⟩ := S.cap_integral
  rw [← hcv]
  refine volume_toReal_of_slices A.isCompact_K.isClosed.measurableSet (L := ObtuseMono.SliceHyp.capL θ f φ)
    (fun y hy x => ?_) (fun y hy x hx => ?_) (fun y hy => ?_) ?_
  · rw [A.mem_K_iff, mk_zero, mk_one, S.inCap_iff hy]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  · rw [A.mem_K_iff, mk_zero, mk_one] at hx
    exact hy ⟨hx.1, hx.2.1⟩
  · linarith [S.capL_le_a hy, S.a_le_half]
  · simpa [show (2 : ℝ) * (Mid θ f / 2) = Mid θ f by ring] using hci

/-- `|S| = 2C − 2N` on the five-phase range (the area (13.4) by slices). -/
theorem volume_sofa_five {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ}
    (S : ObtuseMono.SliceHyp θ f φ ψ a b B) :
    (volume (sofaOfArm θ f)).toReal =
      2 * (∫ t in (0 : ℝ)..(θ - φ), ObtuseMono.rhoB θ φ ψ f t * sin t * (Mid θ f / 2 - Cb1 θ f t))
        - 2 * nicheN θ φ ψ f (ObtuseMono.rhoB θ φ ψ f) := by
  rw [S.volume_eq, ENNReal.toReal_ofReal, ← S.area_identity, nicheN]
  refine intervalIntegral.integral_nonneg S.h0.le fun t ht => ?_
  exact mul_nonneg (S.rho_nonneg t) (by linarith [neg_one_le_cos t])

end Five

/-! ## The assembly -/

/-- **`RefValue θ`** for `π/2 < θ ≤ θ_c` (the field `refValue` of the reference triple). -/
theorem refValue_holds (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity)
    (hσ : ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → FiveSofa.ObtuseSigma θ) :
    ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → RefValue θ := by
  intro θ h0 hc
  rcases lt_or_ge θ θ₂ with h | h
  · have H := tailD_five po hfv h0 h (hσ θ h0 h)
    obtain ⟨a, b, D⟩ := hσ θ h0 h
    have S := ObtuseMono.sliceHyp_branch po hfv ⟨h0, h⟩ D
    exact H.refValue (ObtuseMono.Gobtuse_eq_armO h) (phiG_of_lt h) (by linarith [S.hφm])
      _ (volume_cap_five S) (volume_sofa_five S)
  · obtain ⟨T, h1, h1', hT2, hN, hW, hG0⟩ := three_hyp h hc
    have H := tailD_three h hc
    have A := three_armFacts h hc
    set t₁ := threePhaseAngle θ
    set f := threePhaseArm θ t₁
    have hx0 : ThreeSofa.x0 θ t₁ = Mid θ f / 2 := by
      simp only [ThreeSofa.x0, ThreeSofa.mid, Mid]; rfl
    obtain ⟨hLi, hLv⟩ := T.integral_Lc h1 h1' hT2
    have hK : (volume (capOf θ (sofaOfArm θ f))).toReal =
        2 * ∫ u in (0 : ℝ)..(θ - t₁),
          ThreeSofa.rho θ t₁ u * sin u * (ThreeSofa.x0 θ t₁ - ThreeSofa.cx θ t₁ u) := by
      rw [← hLv]
      refine volume_toReal_of_slices A.isCompact_K.isClosed.measurableSet
        (fun y hy x => ?_) (fun y hy x hx => ?_) (fun y hy => ?_) hLi
      · rw [A.mem_K_iff, mk_zero, mk_one, ← T.cap_iff ⟨hy.1.le, hy.2.le⟩ h1 h1' hT2]
        exact ⟨fun h => h.2.2, fun h' => ⟨hy.1.le, hy.2.le, h'⟩⟩
      · rw [A.mem_K_iff, mk_zero, mk_one] at hx
        exact hy ⟨hx.1, hx.2.1⟩
      · linarith [T.Lc_le_cx0 h1 h1' hT2 hW ⟨hy.1.le, hy.2.le⟩, T.cx0_le_x0 h1 h1' hT2 hW]
    refine H.refValue (Gobtuse_of_le h) (phiG_of_le h) (by linarith [T.t1_lt]) _ hK ?_
    have hV := T.volume_eq h1 h1' hT2 hW hN
    have hI := T.slice_identity
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..(θ - t₁), ThreeSofa.rho θ t₁ u * (1 + cos u) :=
      intervalIntegral.integral_nonneg T.psi_pos.le fun u hu =>
        mul_nonneg (by linarith [(T.rho_mem h1 h1' hT2 hu.2).1]) (by linarith [neg_one_le_cos u])
    change (volume (threePhaseSofa θ t₁)).toReal = _
    rw [hV, ENNReal.toReal_ofReal hnn, ← hI, nicheN]
    have htail : ∫ t in (0 : ℝ)..(θ - t₁), (1 - rho3 θ t₁ t) * sin t * (Mid θ f / 2 - ED1 θ f t) =
        ∫ u in (0 : ℝ)..(θ - t₁),
          (1 - ThreeSofa.rho θ t₁ u) * sin u * (ThreeSofa.x0 θ t₁ - ThreeSofa.ex θ t₁ u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le T.psi_pos.le] at hu
      have e1 : ED1 θ f u = ThreeSofa.ex θ t₁ u := by
        rw [ThreeSofa.ex, T.cx_eq hu.1 hu.2]; rfl
      simp only [rho3, if_pos hu.2, e1, hx0]
    have hcore : ∫ t in (θ / 2)..(θ - t₁),
          -(Ga θ f t * sin (θ - t) - Fa θ f t * sin t) * (Mid θ f / 2 - Q1 θ f t) =
        ∫ u in (θ / 2)..(θ - t₁), -(ThreeSofa.GG θ t₁ u * sin (θ - u) -
          ThreeSofa.FF θ t₁ u * sin u) * (ThreeSofa.x0 θ t₁ - ThreeSofa.qx θ t₁ u) := by
      rw [hx0]; rfl
    rw [htail, hcore]
    ring

end AngledSofa.Obtuse.PatternI
