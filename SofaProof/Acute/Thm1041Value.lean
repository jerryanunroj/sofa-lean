import SofaProof.Acute.Interfaces2
import SofaProof.AcuteMono.RA.Area
import SofaProof.AcuteMono.RA.Height
import SofaProof.FiveSofa.PhiBound

/-!
# Theorem 10.4.1 (value): the niche and the sofa of the five-phase cap

For the five-phase cap `K = fiveCap θ φ ψ lam` at a five-phase root this file proves:

* `supportFn_al`, `supportFn_be`: on `[0, θ]` the walls of the supporting hallway of `K` are the
  walls of the five-phase hallway, `h_K(α(t)) = y(t) · u_α(t)` and `h_K(β(t)) = y(t) · u_β(t)`;
* `mem_wedgeS`: hence `W_K(t)` is the open wedge `InWedge t` of the spec frame;
* `niche_subset` (the first sentence of (S3) of Theorem 10.4.1): `N(K) ⊆ K`;
* `fivePhaseSofa_eq`: `G_θ = K ∖ N(K)` (Theorem 10.5.1, "`G_θ = K ∖ N(K)`");
* `areaθ_fiveCap`: `A(K) = |K| − |N(K)| = |G_θ|`.

The only step of the "Value" paragraph of the proof of Theorem 10.4.1 left open is the identity
`Q_θ(K, B_K, D_K) = |K| − |N(K)|`: by (S3) the `J`-terms of `Q_θ` are `J` of the boundary of
`N(K)` traversed clockwise. It is stated as the named `Prop` `FiveQValue`, and
`thm1041Value_of` derives `Thm1041Value` from it.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

namespace Setup

open Real Set Sofa MeasureTheory FivePhase
open scoped RealInnerProductSpace

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

theorem mem_fiveCap (p : ℝ²) :
    p ∈ Acute.fiveCap θ φ ψ lam ↔ InCap θ 𝔣 (p 0) (p 1) := Iff.rfl

/-- The outer contact `c_α(t)` lies in `K`. -/
theorem Ca_mem {t : ℝ} (ht : t ∈ Icc 0 θ) :
    pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t) ∈ Acute.fiveCap θ φ ψ lam := by
  rw [S.mem_fiveCap, pt_zero, pt_one]; exact S.inCap_Ca ht

/-- The outer contact `c_β(t)` lies in `K` (mirror image of `c_α(θ - t)`). -/
theorem Cb_mem {t : ℝ} (ht : t ∈ Icc 0 θ) :
    pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) ∈ Acute.fiveCap θ φ ψ lam := by
  rw [S.mem_fiveCap, pt_zero, pt_one, Cb1_eq S.hf, Cb2_eq S.hf]
  exact inCap_mirror S.hf (S.inCap_Ca ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- `h_K(α(t)) = y(t) · u_α(t)` for `t ∈ [0, θ]`. -/
theorem supportFn_al {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn (Acute.fiveCap θ φ ψ lam) (Acute.al θ t) =
      Y1 θ 𝔣 t * sin (θ - t) + Y2 θ 𝔣 t * cos (θ - t) := by
  have hub : ∀ p ∈ Acute.fiveCap θ φ ψ lam,
      ⟪p, u (Acute.al θ t)⟫ ≤ Y1 θ 𝔣 t * sin (θ - t) + Y2 θ 𝔣 t * cos (θ - t) := by
    intro p hp
    have := (hp.2.2 t ht).1
    rw [Acute.inner_u_al]; unfold aval at this; linarith
  have hval : proj (Acute.al θ t) (pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t)) =
      Y1 θ 𝔣 t * sin (θ - t) + Y2 θ 𝔣 t * cos (θ - t) := by
    have := aval_Ca_self θ 𝔣 t
    unfold aval at this
    simp only [proj, Acute.inner_u_al, pt_zero, pt_one]; linarith
  apply le_antisymm
  · exact csSup_le ⟨_, mem_image_of_mem _ (S.Ca_mem ht)⟩
      (by rintro _ ⟨p, hp, rfl⟩; exact hub p hp)
  · rw [← hval]
    exact le_csSup ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hub p hp⟩
      (mem_image_of_mem _ (S.Ca_mem ht))

/-- `h_K(β(t)) = y(t) · u_β(t)` for `t ∈ [0, θ]`. -/
theorem supportFn_be {t : ℝ} (ht : t ∈ Icc 0 θ) :
    supportFn (Acute.fiveCap θ φ ψ lam) (Acute.be t) =
      -(Y1 θ 𝔣 t * sin t) + Y2 θ 𝔣 t * cos t := by
  have hub : ∀ p ∈ Acute.fiveCap θ φ ψ lam,
      ⟪p, u (Acute.be t)⟫ ≤ -(Y1 θ 𝔣 t * sin t) + Y2 θ 𝔣 t * cos t := by
    intro p hp
    have := (hp.2.2 t ht).2
    rw [Acute.inner_u_be]; unfold bval at this; linarith
  have hval : proj (Acute.be t) (pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t)) =
      -(Y1 θ 𝔣 t * sin t) + Y2 θ 𝔣 t * cos t := by
    have := bval_Cb_self θ 𝔣 t
    unfold bval at this
    simp only [proj, Acute.inner_u_be, pt_zero, pt_one]; linarith
  apply le_antisymm
  · exact csSup_le ⟨_, mem_image_of_mem _ (S.Cb_mem ht)⟩
      (by rintro _ ⟨p, hp, rfl⟩; exact hub p hp)
  · rw [← hval]
    exact le_csSup ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hub p hp⟩
      (mem_image_of_mem _ (S.Cb_mem ht))

/-- `W_K(t)` is the open wedge of the five-phase hallway at time `t ∈ [0, θ]`. -/
theorem mem_wedgeS {t : ℝ} (ht : t ∈ Icc 0 θ) (p : ℝ²) :
    p ∈ Acute.wedgeS θ (Acute.fiveCap θ φ ψ lam) t ↔ InWedge θ 𝔣 t (p 0) (p 1) := by
  simp only [Acute.wedgeS, mem_inter_iff, hpLt, mem_ofPred_eq, S.supportFn_al ht, S.supportFn_be ht,
    Acute.inner_u_al, Acute.inner_u_be, InWedge, aval, bval]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The niche of `K` in the spec frame. -/
theorem mem_niche (p : ℝ²) :
    p ∈ Acute.nicheθ θ θ (Acute.fiveCap θ φ ψ lam) ↔
      0 ≤ p 1 ∧ ∃ t ∈ Ioo 0 θ, InWedge θ 𝔣 t (p 0) (p 1) := by
  simp only [Acute.nicheθ, Acute.fanθ, mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop,
    Acute.inner_u_al, sub_self, sin_zero, cos_zero, mul_zero, mul_one, zero_add]
  constructor
  · rintro ⟨⟨h0, -⟩, t, ht, hw⟩
    exact ⟨h0, t, ht, (S.mem_wedgeS (Ioo_subset_Icc_self ht) p).mp hw⟩
  · rintro ⟨h0, t, ht, hw⟩
    exact ⟨⟨h0, h0⟩, t, ht, (S.mem_wedgeS (Ioo_subset_Icc_self ht) p).mpr hw⟩

/-- A point on or above the floor that lies in a wedge lies in the cap: it is below the niche
boundary `Σ` (Proposition 10.6.6 (iii)). -/
theorem inCap_of_inWedge (hH : FiveHeight θ φ ψ lam) {x y t : ℝ} (hy0 : 0 ≤ y)
    (ht : t ∈ Icc 0 θ) (hwt : InWedge θ 𝔣 t x y) : InCap θ 𝔣 x y := by
  have hθ : θ ∈ Icc (θ - ψ) θ := ⟨by linarith [S.φpos, S.φψ], le_rfl⟩
  have h0ψ : (0 : ℝ) ∈ Icc 0 ψ := ⟨le_rfl, by linarith [S.φpos, S.φψ]⟩
  have hxR : x < EB1 θ 𝔣 θ := by
    by_contra hx
    exact S.not_inWedge_of_ge_EB hθ ht (not_lt.mp hx) (by rw [S.EB2_self]; exact hy0) hwt
  have hxL : ED1 θ 𝔣 0 < x := by
    by_contra hx
    exact S.not_inWedge_of_le_ED h0ψ ht (not_lt.mp hx) (by rw [S.ED2_zero]; exact hy0) hwt
  have hy : y < sigH θ φ ψ lam x := by
    obtain ⟨hσ, -⟩ := S.sigma_point ⟨hxL.le, hxR.le⟩
    by_contra hle
    push Not at hle
    have := not_inWedge_up S.h0 S.h1 (h := y - sigH θ φ ψ lam x) ht (by linarith)
      (S.sigma_not_inWedge hσ ht)
    simp only [pt_zero, pt_one] at this
    rw [show sigH θ φ ψ lam x + (y - sigH θ φ ψ lam x) = y by ring] at this
    exact this hwt
  exact ((S.mem_niche_iff hH x y).mpr ⟨⟨hxL, hxR⟩, hy0, hy⟩).1

/-- **Theorem 10.4.1 (S3)**, first sentence: the niche is contained in `K`. -/
theorem niche_subset (hH : FiveHeight θ φ ψ lam) :
    Acute.nicheθ θ θ (Acute.fiveCap θ φ ψ lam) ⊆ Acute.fiveCap θ φ ψ lam := by
  intro p hp
  obtain ⟨hy0, t, ht, hw⟩ := (S.mem_niche p).mp hp
  exact S.inCap_of_inWedge hH hy0 (Ioo_subset_Icc_self ht) hw

/-- `G_θ = K ∖ N(K)`. -/
theorem fivePhaseSofa_eq :
    fivePhaseSofa θ φ ψ lam =
      Acute.fiveCap θ φ ψ lam \ Acute.nicheθ θ θ (Acute.fiveCap θ φ ψ lam) := by
  ext p
  rw [S.mem_sofa_iff, mem_sdiff, S.mem_fiveCap, S.mem_niche]
  constructor
  · rintro ⟨hc, hw⟩
    exact ⟨hc, fun ⟨_, t, ht, hwt⟩ => hw t (Ioo_subset_Icc_self ht) hwt⟩
  · rintro ⟨hc, hn⟩
    refine ⟨hc, fun t ht hwt => ?_⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have := hwt.2
      simp only [bval, sin_zero, cos_zero, mul_zero, neg_zero, mul_one, zero_add,
        Y2_zero] at this
      linarith [hc.1]
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · subst h'
      have := hwt.1
      simp only [aval, sub_self, sin_zero, cos_zero, mul_zero, mul_one, zero_add,
        Y2_self S.hf] at this
      linarith [hc.1]
    exact hn ⟨hc.1, t, ⟨h, h'⟩, hwt⟩

/-- `A(K) = |K| − |N(K)| = |G_θ|`. -/
theorem areaθ_fiveCap (hH : FiveHeight θ φ ψ lam) :
    Acute.areaθ θ θ (Acute.fiveCap θ φ ψ lam) = (volume (fivePhaseSofa θ φ ψ lam)).toReal := by
  set K := Acute.fiveCap θ φ ψ lam
  have hsub : fivePhaseSofa θ φ ψ lam ⊆ K := fun p hp => ((S.mem_sofa_iff p).mp hp).1
  have hN : Acute.nicheθ θ θ K = K \ fivePhaseSofa θ φ ψ lam := by
    rw [S.fivePhaseSofa_eq, sdiff_sdiff_cancel_left (S.niche_subset hH)]
  have hK : volume K ≠ ⊤ := by
    show volume (cap θ 𝔣) ≠ ⊤
    rw [S.volume_cap]; exact ENNReal.ofReal_ne_top
  have hG : volume (fivePhaseSofa θ φ ψ lam) ≠ ⊤ := ne_top_of_le_ne_top hK (measure_mono hsub)
  rw [Acute.areaθ, hN, measure_sdiff hsub (isClosed_sofaOfArm _ _).measurableSet.nullMeasurableSet hG,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hK]
  ring

end Setup

/-- **Proposition A.5.1** at every five-phase root, `φ* < θ ≤ π / 2`. -/
theorem fiveHeight_of_root {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ Real.pi / 2)
    (hs : FivePhaseSpec θ φ ψ lam) : FiveHeight θ φ ψ lam :=
  fiveHeight (φStar_pos'.trans hθ) h1 hs (two_mul_add_pi_le_of_root hθ h1 hs.root)

end RA

end FiveSofa

namespace Acute

open Real Set Sofa MeasureTheory

/-- **The value step of Theorem 10.4.1** (the "Value" paragraph of its proof, using (S3)): at
a five-phase root, `Q_θ(K, B_K, D_K) = |K| − |N(K)|` for the five-phase cap `K`. By (S3) the
two connecting segments `J(Y_D, q^L)`, `J(q^R, X_B)` of `Q_θ` (Definition 9.5.1) are degenerate,
and `J(d_D) − J(q_K|_I) + J(b_B)` is `J` of the boundary of `N(K)` traversed clockwise, which is
`−|N(K)|`. -/
def FiveQValue : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
    Qθ θ φ (fiveCap θ φ ψ lam) (Bcut θ φ (fiveCap θ φ ψ lam)) (Dcut θ φ (fiveCap θ φ ψ lam)) =
      areaθ θ θ (fiveCap θ φ ψ lam)

/-- `N(K) ⊆ K` for the five-phase cap at every five-phase root (Theorem 10.4.1 (S3)). -/
theorem fiveCap_niche_subset {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hs : FivePhaseSpec θ φ ψ lam) : nicheθ θ θ (fiveCap θ φ ψ lam) ⊆ fiveCap θ φ ψ lam :=
  (⟨φStar_pos'.trans hθ, h1, hs⟩ : FiveSofa.RA.Setup θ φ ψ lam).niche_subset
    (FiveSofa.RA.fiveHeight_of_root hθ h1 hs)

/-- `A(K) = |G_θ|` for the five-phase cap at every five-phase root. -/
theorem areaθ_fiveCap {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hs : FivePhaseSpec θ φ ψ lam) :
    areaθ θ θ (fiveCap θ φ ψ lam) = (volume (fivePhaseSofa θ φ ψ lam)).toReal :=
  (⟨φStar_pos'.trans hθ, h1, hs⟩ : FiveSofa.RA.Setup θ φ ψ lam).areaθ_fiveCap
    (FiveSofa.RA.fiveHeight_of_root hθ h1 hs)

/-- **Theorem 10.4.1** (value), from the `J`-identity `FiveQValue`. -/
theorem thm1041Value_of (h : FiveQValue) : Thm1041Value := fun θ hθ h1 φ ψ lam hs => by
  rw [h θ hθ h1 φ ψ lam hs, areaθ_fiveCap hθ h1 hs]

end Acute

end AngledSofa
