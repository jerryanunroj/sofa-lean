import SofaProof.Obtuse.PatternI.W2092GFrame
import SofaProof.ObtuseMono.AreaFormula

/-!
# The facts on `G_θ` on the five-phase range `(π/2, θ₂)`

For `π/2 < θ < θ₂`, `G_θ = sofaOfArm θ f` with `f = armO θ`, the obtuse five-phase arm. We
prove the hypotheses `ArmFacts` of `W2092GFrame.lean` from the slice data `SliceHyp` of
`ObtuseMono/SliceArea.lean`. At the branch constants these come from the niche-boundary data of
Theorem 13.5.4 (`FiveSofa.ObtuseSigma`) and the validity conditions (`FiveSofa.FiveValidity`),
by `ObtuseMono.sliceHyp_branch`.

* *Contacts.* For `0 < r ≤ θ − φ` the contact point `c_β(r)` lies in the cap
  (Lemma 13.3.3, `SliceHyp.bval_Cb_le`, and its mirror image). It lies left of the rectangle
  `[a, b] × [0, 1]` of the cap, hence left of the left half of `Σ`. So it misses the wedges,
  whose slices are the open intervals between the two halves of `Σ` (Lemma 8.5.5,
  `SliceHyp.wedgeSlice_eq_Ioo`). The case `r = 0` follows by continuity. On the last phase
  `ρ_β = 0`, so `c_β` does not move.
* `f(0) = 1/s` is `SliceHyp.hf0`, and `q₂ ≤ q₂(θ/2) ≤ 1` is `SigmaData.Q2_le_top`,
  `SliceHyp.H_le_one`.

## Main statements

* `ObtuseMono.SliceHyp.armFacts`: `ArmFacts θ f` from `SliceHyp θ f φ ψ a b B`.
* `five_armFacts`, `five_gobtuseFacts`: the branch statements on `(π/2, θ₂)`.
-/

noncomputable section

namespace AngledSofa.ObtuseMono.SliceHyp

open Real Set Sofa MeasureTheory FiveSofa
open AngledSofa.Obtuse.PatternI (ArmFacts)

variable {θ : ℝ} {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ} (S : SliceHyp θ f φ ψ a b B)
include S

/-- `c_β` is at rest on the last phase `[θ − φ, θ]`. -/
theorem Cb_rest {t : ℝ} (ht : t ∈ Icc (θ - φ) θ) :
    Cb1 θ f t = Cb1 θ f (θ - φ) ∧ Cb2 θ f t = Cb2 θ f (θ - φ) := by
  have hd1 : ∀ x ∈ Ioo (θ - φ) t, x ∉ B → HasDerivAt (Cb1 θ f) 0 x := fun x hx hB => by
    have := S.hasDerivAt_Cb1 ⟨S.χ_pos.trans hx.1, hx.2.trans_le ht.2⟩ hB
    rwa [S.rho_V hx.1, zero_mul, neg_zero] at this
  have hd2 : ∀ x ∈ Ioo (θ - φ) t, x ∉ B → HasDerivAt (Cb2 θ f) 0 x := fun x hx hB => by
    have := S.hasDerivAt_Cb2 ⟨S.χ_pos.trans hx.1, hx.2.trans_le ht.2⟩ hB
    rwa [S.rho_V hx.1, zero_mul, neg_zero] at this
  have e1 := integral_eq_sub_off (F := Cb1 θ f) (F' := fun _ => 0) S.hB ht.1
    (continuous_Cb1 S.hf).continuousOn hd1 intervalIntegrable_const
  have e2 := integral_eq_sub_off (F := Cb2 θ f) (F' := fun _ => 0) S.hB ht.1
    (continuous_Cb2 S.hf).continuousOn hd2 intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at e1 e2
  constructor <;> linarith

/-- The contact point `c_β(r)` lies left of the rectangle of the cap, for `0 < r < θ`. -/
theorem Cb1_le_a {r : ℝ} (hr : r ∈ Ioo 0 θ) (hy : Cb2 θ f r ∈ Icc (0 : ℝ) 1) :
    Cb1 θ f r ≤ a := by
  have hc := (S.D.rect a ⟨le_rfl, S.a_le_b⟩ _ hy).2.2 r ⟨hr.1.le, hr.2.le⟩
  have hb := hc.2
  rw [bval_sub θ f r a _ (Cb1 θ f r) (Cb2 θ f r), bval_Cb_self, sub_self, zero_mul,
    add_zero] at hb
  have := sin_pos_of_pos_of_lt_pi hr.1 (hr.2.trans S.hπ)
  nlinarith

theorem Cb2_mem {r : ℝ} (hr : r ∈ Icc 0 (θ - φ)) : Cb2 θ f r ∈ Icc (0 : ℝ) 1 := by
  constructor
  · have := S.Cb2_strictAnti.antitoneOn hr ⟨S.χ_pos.le, le_rfl⟩ hr.2
    rwa [S.Cb2_χ] at this
  · have := S.Cb2_strictAnti.antitoneOn ⟨le_rfl, S.χ_pos.le⟩ hr hr.1
    rwa [S.Cb2_zero] at this

theorem contact_pos {r : ℝ} (hr : r ∈ Ioc 0 (θ - φ)) :
    !₂[Cb1 θ f r, Cb2 θ f r] ∈ sofaOfArm θ f := by
  have hr' : r ∈ Icc 0 (θ - φ) := ⟨hr.1.le, hr.2⟩
  have hrθ : r ∈ Ioo 0 θ := ⟨hr.1, hr.2.trans_lt S.χ_lt⟩
  have hy := S.Cb2_mem hr'
  have hle := S.Cb1_le_a hrθ hy
  have hab := S.a_le_b
  have hmid := S.D.rect_mid
  rw [mem_sofaOfArm_iff' S.h0 S.hs.ne' S.hf, Obtuse.PatternI.mk_zero, Obtuse.PatternI.mk_one]
  refine ⟨⟨hy.1, hy.2, fun t ht => ⟨?_, S.bval_Cb_le ht ⟨hrθ.1.le, hrθ.2.le⟩⟩⟩, fun t ht hw => ?_⟩
  · have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hb := S.bval_Cb_le ht' ⟨hrθ.1.le, hrθ.2.le⟩
    rw [aval_eq_bval S.hf, bval_sub θ f (θ - t) _ _ (Cb1 θ f r) (Cb2 θ f r), sub_self,
      zero_mul, add_zero]
    have := sin_nonneg_of_nonneg_of_le_pi ht'.1 (ht'.2.trans S.hπ.le)
    nlinarith
  · have hyH : Cb2 θ f r < Q2 θ f (θ / 2) :=
      (lt_Q2_of_inWedge S.h0 S.hπ ht hw).trans_le (S.D.Q2_le_top ht)
    have hx : Cb1 θ f r ∈ wedgeSlice θ f (Cb2 θ f r) := ⟨t, ht, hw⟩
    rw [S.wedgeSlice_eq_Ioo ⟨hy.1, hyH⟩] at hx
    have := S.a_le_σL ⟨hy.1, hyH.le⟩
    linarith [hx.1]

/-- **The contacts** `c_β(t) ∈ G_θ` for `t ∈ [0, θ]`. -/
theorem contact {t : ℝ} (ht : t ∈ Icc 0 θ) : !₂[Cb1 θ f t, Cb2 θ f t] ∈ sofaOfArm θ f := by
  have hcl : IsClosed (sofaOfArm θ f) := (Obtuse.isCompact_sofaOfArm S.h0 S.hπ f).isClosed
  have hcont : Continuous fun r => (!₂[Cb1 θ f r, Cb2 θ f r] : ℝ²) := by
    have h1 := continuous_Cb1 (θ := θ) S.hf
    have h2 := continuous_Cb2 (θ := θ) S.hf
    fun_prop
  have hIcc : ∀ r ∈ Icc 0 (θ - φ), !₂[Cb1 θ f r, Cb2 θ f r] ∈ sofaOfArm θ f := by
    have hsub : Icc 0 (θ - φ) ⊆ closure (Ioc 0 (θ - φ)) := by
      rw [closure_Ioc S.χ_pos.ne]
    intro r hr
    have hm := closure_mono (s := Ioc 0 (θ - φ))
      (t := (fun r => (!₂[Cb1 θ f r, Cb2 θ f r] : ℝ²)) ⁻¹' sofaOfArm θ f)
      (fun r hr => S.contact_pos hr) (hsub hr)
    exact (hcl.preimage hcont).closure_subset hm
  rcases le_total t (θ - φ) with h | h
  · exact hIcc t ⟨ht.1, h⟩
  · obtain ⟨e1, e2⟩ := S.Cb_rest ⟨h, ht.2⟩
    rw [e1, e2]
    exact hIcc _ ⟨S.χ_pos.le, le_rfl⟩

/-- **`ArmFacts` from the slice data.** -/
theorem armFacts : ArmFacts θ f :=
  ⟨S.h0, S.hπ, S.hf, fun _ ht => S.contact ht, S.hf0,
    fun _ ht => (S.D.Q2_le_top ht).trans S.H_le_one⟩

end AngledSofa.ObtuseMono.SliceHyp

namespace AngledSofa.Obtuse.PatternI

open Real Set

/-- **`ArmFacts` for the five-phase arm** on `(π/2, θ₂)`, from the niche-boundary data
(`ObtuseSigma`, Theorem 13.5.4) and the validity conditions (`FiveValidity`). -/
theorem five_armFacts (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity) {θ : ℝ}
    (h0 : π / 2 < θ) (h2 : θ < θ₂) (hσ : FiveSofa.ObtuseSigma θ) :
    ArmFacts θ (ObtuseMono.armO θ) := by
  obtain ⟨a, b, D⟩ := hσ
  exact (ObtuseMono.sliceHyp_branch po hfv ⟨h0, h2⟩ D).armFacts

/-- **`GobtuseFacts θ` on the five-phase range `(π/2, θ₂)`**, given that `G_θ` is regularly
closed (Proposition 20.9.1). -/
theorem five_gobtuseFacts (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity) {θ : ℝ}
    (h0 : π / 2 < θ) (h2 : θ < θ₂) (hσ : FiveSofa.ObtuseSigma θ)
    (hreg : closure (interior (Gobtuse θ)) = Gobtuse θ) : GobtuseFacts θ := by
  have hG := ObtuseMono.Gobtuse_eq_armO h2
  exact (five_armFacts po hfv h0 h2 hσ).gobtuseFacts hG (hG ▸ hreg)

end AngledSofa.Obtuse.PatternI
