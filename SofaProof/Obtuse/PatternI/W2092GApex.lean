import SofaProof.Obtuse.PatternI.W2092GThree
import SofaProof.Obtuse.PatternI.W2092GFive

/-!
# The apices of `G_θ` lie right of `c_β₁(0)` (toward `ApexRect2092`)

The proof of Lemma 20.9.2 (last paragraph) locates every apex `q(u)`, `u ∈ [0, θ]`, in the
closure of the swept niche above the floor. We prove the horizontal half of this statement:
`c_β₁(0) ≤ q₁(u)`.

* `ArmFacts.Q1_ge`: suppose every point of the strip in an open wedge lies right of `c`, and
  `q₂ > 0` on `(0, θ)`. Then `c ≤ q₁` on `[0, θ]`. The points
  `q(t) − ε (u_α(t) + u_β(t))`, `ε > 0` small, lie in `W(t)` and in the strip. Then let `ε → 0`,
  and use continuity at the ends.
* `ArmFacts.Q2_nonneg`: `q₂ ≥ 0` on `[0, θ]`.
* For both families, the wedges lie right of `c_β₁(0)` above the floor. For the three-phase
  family this is the swept niche with `c_β₁(0) ≤ Ln` (Section 16.5.1). For the five-phase
  family it is Lemma 8.5.5 (`SliceHyp.wedgeSlice_eq_Ioo`) with `c_β₁(0) ≤ a ≤ σ_L`.

## Main statements

* `ArmFacts.Q1_ge`, `ArmFacts.Q2_nonneg`.
* `three_apex`, `five_apex`: `c_β₁(0) ≤ q₁` and `0 ≤ q₂` on `[0, θ]`, and `q₂ > 0` on `(0, θ)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.FiveSofa (aval bval InCap InWedge Y1 Y2 Q1 Q2 Ca1 Ca2 Cb1 Cb2 Mid)

variable {θ : ℝ} {f : ℝ → ℝ}

namespace ArmFacts

variable (A : ArmFacts θ f)
include A

omit A in
theorem Q2_zero : Q2 θ f 0 = 0 := by simp [Q2, FiveSofa.Y2_zero]

theorem Q2_nonneg (hpos : ∀ t ∈ Ioo 0 θ, 0 < Q2 θ f t) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    0 ≤ Q2 θ f t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, Q2_zero]
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · have e := FiveSofa.Q2_sub (θ := θ) A.sin_pos.ne' A.cont 0
    rw [sub_zero] at e
    rw [h', e, Q2_zero]
  exact (hpos t ⟨h, h'⟩).le

/-- The apex lies right of `c` when the wedges above the floor do. -/
theorem Q1_ge {c : ℝ}
    (hN : ∀ t ∈ Icc 0 θ, ∀ x y : ℝ, 0 ≤ y → y ≤ 1 → InWedge θ f t x y → c ≤ x)
    (hpos : ∀ t ∈ Ioo 0 θ, 0 < Q2 θ f t) {t : ℝ} (ht : t ∈ Icc 0 θ) : c ≤ Q1 θ f t := by
  have hs := A.sin_pos
  have hcθ : 0 < 1 + cos θ := by
    have := cos_lt_cos_of_nonneg_of_le_pi A.pos.le le_rfl A.lt
    rw [cos_pi] at this; linarith
  have hopen : ∀ t ∈ Ioo 0 θ, c ≤ Q1 θ f t := by
    intro t ht
    have ht' : t ∈ Icc 0 θ := Ioo_subset_Icc_self ht
    set m := sin (θ - t) - sin t
    set k := cos (θ - t) + cos t
    have hk : 0 ≤ k := by
      have e : k = 2 * cos (θ / 2) * cos (t - θ / 2) := by
        simp only [k]
        rw [show θ - t = θ / 2 - (t - θ / 2) by ring, show t = θ / 2 + (t - θ / 2) by ring,
          cos_sub, cos_add]
        ring_nf
      rw [e]
      have h1 : 0 ≤ cos (θ / 2) :=
        cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, A.pos], by linarith [A.lt]⟩
      have h2 : 0 ≤ cos (t - θ / 2) :=
        cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, A.lt], by linarith [ht.2, A.lt]⟩
      positivity
    have hq := hpos t ht
    have hq1 := A.height t ht'
    by_contra hlt
    push Not at hlt
    set δ := c - Q1 θ f t
    have hδ : 0 < δ := by simp only [δ]; linarith
    set ε := min (Q2 θ f t / (k + 1)) (δ / (2 * (|m| + 1)))
    have hε : 0 < ε := lt_min (div_pos hq (by linarith)) (div_pos hδ (by positivity))
    have hε1 : ε * (k + 1) ≤ Q2 θ f t := by
      have := min_le_left (Q2 θ f t / (k + 1)) (δ / (2 * (|m| + 1)))
      rwa [le_div_iff₀ (by linarith)] at this
    have hε2 : ε * (2 * (|m| + 1)) ≤ δ := by
      have := min_le_right (Q2 θ f t / (k + 1)) (δ / (2 * (|m| + 1)))
      rwa [le_div_iff₀ (by positivity)] at this
    have hw : InWedge θ f t (Q1 θ f t - ε * m) (Q2 θ f t - ε * k) := by
      have ha := FiveSofa.aval_Q_self hs.ne' f t
      have hb := FiveSofa.bval_Q_self θ f t
      have e1 : aval θ f t (Q1 θ f t - ε * m) (Q2 θ f t - ε * k) =
          aval θ f t (Q1 θ f t) (Q2 θ f t) - ε * (1 + cos θ) := by
        simp only [aval, m, k]
        have : cos θ = cos (θ - t) * cos t - sin (θ - t) * sin t := by
          rw [← cos_add]; ring_nf
        rw [this]
        linear_combination (-ε) * sin_sq_add_cos_sq (θ - t)
      have e2 : bval θ f t (Q1 θ f t - ε * m) (Q2 θ f t - ε * k) =
          bval θ f t (Q1 θ f t) (Q2 θ f t) - ε * (1 + cos θ) := by
        simp only [bval, m, k]
        have : cos θ = cos (θ - t) * cos t - sin (θ - t) * sin t := by
          rw [← cos_add]; ring_nf
        rw [this]
        linear_combination (-ε) * sin_sq_add_cos_sq t
      constructor
      · rw [e1, ha]; nlinarith
      · rw [e2, hb]; nlinarith
    have hy0 : 0 ≤ Q2 θ f t - ε * k := by nlinarith
    have hy1 : Q2 θ f t - ε * k ≤ 1 := by nlinarith
    have := hN t ht' _ _ hy0 hy1 hw
    have hm : -(ε * |m|) ≤ ε * m := by
      have := neg_abs_le m; nlinarith
    have : ε * |m| ≤ δ / 2 := by nlinarith [abs_nonneg m]
    simp only [δ] at this
    linarith
  have hcl : IsClosed {t : ℝ | c ≤ Q1 θ f t} :=
    isClosed_le continuous_const (FiveSofa.continuous_Q1 A.cont)
  have hsub : Icc 0 θ ⊆ closure (Ioo 0 θ) := by rw [closure_Ioo A.pos.ne]
  exact hcl.closure_subset (closure_mono (fun t ht => hopen t ht) (hsub ht))

end ArmFacts

/-- The apex facts on the three-phase range `[θ₂, θc]`. -/
theorem three_apex {θ : ℝ} (h2 : θ₂ ≤ θ) (hc : θ ≤ θc) :
    let f := threePhaseArm θ (threePhaseAngle θ)
    (∀ t ∈ Ioo 0 θ, 0 < Q2 θ f t) ∧ ∀ t ∈ Icc 0 θ, Cb1 θ f 0 ≤ Q1 θ f t := by
  intro f
  obtain ⟨H, h1, h1', hT2, hN, hW, hG0⟩ := three_hyp h2 hc
  have A := three_armFacts h2 hc
  have hpos : ∀ t ∈ Ioo 0 θ, 0 < Q2 θ f t := fun t ht => H.qy_pos h1 hG0 ht
  refine ⟨hpos, fun t ht => A.Q1_ge (fun s hs x y hy0 hy1 hw => ?_) hpos ht⟩
  have hw' : ∃ s ∈ Icc 0 θ, ThreeSofa.aW θ f s x y < -1 ∧ ThreeSofa.bW θ f s x y < -1 :=
    ⟨s, hs, hw⟩
  obtain ⟨hyH, hl, -⟩ := (hN x y hy0 hy1).1 hw'
  have := H.cx0_le_Ln h1 h1' hT2 hW ⟨hy0, hyH.le⟩
  rw [H.cx_zero] at this
  change ThreeSofa.Cb0 θ f 0 ≤ x
  linarith

end AngledSofa.Obtuse.PatternI

namespace AngledSofa.ObtuseMono.SliceHyp

open Real Set FiveSofa

variable {θ : ℝ} {f : ℝ → ℝ} {φ ψ a b : ℝ} {B : Set ℝ} (S : ObtuseMono.SliceHyp θ f φ ψ a b B)
include S

theorem Cb1_zero_le_a : Cb1 θ f 0 ≤ a := by
  have hcl : IsClosed {r : ℝ | Cb1 θ f r ≤ a} :=
    isClosed_le (continuous_Cb1 S.hf) continuous_const
  have hsub : (0 : ℝ) ∈ closure (Ioc 0 (θ - φ)) := by
    rw [closure_Ioc S.χ_pos.ne]; exact ⟨le_rfl, S.χ_pos.le⟩
  refine hcl.closure_subset (closure_mono (fun r hr => ?_) hsub)
  exact S.Cb1_le_a ⟨hr.1, hr.2.trans_lt S.χ_lt⟩ (S.Cb2_mem ⟨hr.1.le, hr.2⟩)

theorem Q2_pos {t : ℝ} (ht : t ∈ Ioo 0 θ) : 0 < Q2 θ f t := by
  have hz : Q2 θ f 0 = 0 := by simp [Q2, Y2_zero]
  rcases le_total t (θ / 2) with h | h
  · have := S.D.Q2_mono ⟨le_rfl, by linarith [S.h0]⟩ ⟨ht.1.le, h⟩ ht.1
    rwa [hz] at this
  · have := S.D.Q2_anti ⟨h, ht.2.le⟩ ⟨by linarith [S.h0], le_rfl⟩ ht.2
    have e := Q2_sub (θ := θ) S.hs.ne' S.hf 0
    rw [sub_zero] at e
    rwa [e, hz] at this

theorem apex : (∀ t ∈ Ioo 0 θ, 0 < Q2 θ f t) ∧ ∀ t ∈ Icc 0 θ, Cb1 θ f 0 ≤ Q1 θ f t := by
  refine ⟨fun t ht => S.Q2_pos ht,
    fun t ht => S.armFacts.Q1_ge (fun s hs x y hy0 _ hw => ?_) (fun t ht => S.Q2_pos ht) ht⟩
  have hyH : y < Q2 θ f (θ / 2) :=
    (lt_Q2_of_inWedge S.h0 S.hπ hs hw).trans_le (S.D.Q2_le_top hs)
  have hx : x ∈ wedgeSlice θ f y := ⟨s, hs, hw⟩
  rw [S.wedgeSlice_eq_Ioo ⟨hy0, hyH⟩] at hx
  have := S.a_le_σL ⟨hy0, hyH.le⟩
  linarith [hx.1, S.Cb1_zero_le_a]

end AngledSofa.ObtuseMono.SliceHyp

namespace AngledSofa.Obtuse.PatternI

open Real Set
open AngledSofa.FiveSofa (Q1 Q2 Cb1)

/-- The apex facts on the five-phase range `(π/2, θ₂)`. -/
theorem five_apex (po : ObtuseParameters) (hfv : FiveSofa.FiveValidity) {θ : ℝ}
    (h0 : π / 2 < θ) (h2 : θ < θ₂) (hσ : FiveSofa.ObtuseSigma θ) :
    let f := ObtuseMono.armO θ
    (∀ t ∈ Ioo 0 θ, 0 < Q2 θ f t) ∧ ∀ t ∈ Icc 0 θ, Cb1 θ f 0 ≤ Q1 θ f t := by
  obtain ⟨a, b, D⟩ := hσ
  exact (ObtuseMono.sliceHyp_branch po hfv ⟨h0, h2⟩ D).apex

end AngledSofa.Obtuse.PatternI
