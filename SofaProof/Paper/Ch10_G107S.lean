import SofaProof.Paper.Ch10_G107Defs
import SofaProof.Paper.Ch04_D412
import SofaProof.Acute.Cap

/-!
# Lemma 10.7.4: the sofa of a corner path

**Lemma 10.7.4 (The sofa of a corner path).** If `q = q_K` for a cap `K`, then
`S(q) = K ∖ N(K)`.

Here a cap is a cap of Definition 4.1.2 (`Obtuse.IsCapI θ K`: a convex body `K ⊆ P` with
`h_K(π/2) = 1` and `K = P ∩ ⋂_{ω ∈ J} H_K(ω)`, `J = [π/2 − θ, π/2 + θ]`), `q_K = Acute.innerC θ K`
is its corner path (`q_K · u_α = h_K(α(t)) − 1`, `q_K · u_β = h_K(β(t)) − 1`, Lemma 2.4.2), and
`N(K) = ⋃_{0 ≤ t ≤ θ} W_K(t)` is the niche of Definition 4.1.2 (`Obtuse.nicheI θ K`). Guttesen's
set `S(q)` is `G107.sofa θ q` (`Ch10_G107Defs.lean`). Only the values of `q` on `[0, θ]` enter
`S(q)`, so the hypothesis is `q = q_K` on `[0, θ]`.

The lemma holds for every `0 < θ < π` (the definitions of Definition 4.1.2 make sense there; the
proof uses only `sin θ ≠ 0`, `1 + cos θ ≠ 0` and `θ ≥ 0`).

## Main statements

* `lemma1074`: Lemma 10.7.4 as printed, for every cap of Definition 4.1.2 and `0 < θ < π`.
* `lemma1074_wedge`: `W_q(t) = W_K(t)` for `q = q_K`.
* `g107_sdiff_nicheI_eq`: for `K ⊆ P` with `h_K(π/2) = 1`, the niche of Definition 4.1.2 and the
  truncated niche `Υ ∩ ⋃_{0 < t < θ} W_K(t)` of Definition 5.3.5 (`Acute.nicheθ θ θ K`, used for
  `S_θ` in Chapter 8 and for `G_θ` in Chapter 10) remove the same points from `K`.
* `lemma1074_capθ`: hence, for `0 < θ ≤ π/2` and a θ-cap `K` (Definition 5.3.1, the caps of
  Chapters 8 and 10), `S(q_K) = K ∖ N(K)` with either niche.
-/

noncomputable section

namespace AngledSofa.Paper.G107

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-- The two niches remove the same points from a set `K ⊆ P` with `h_K(π/2) = 1`: the endpoint
wedges `W_K(0)`, `W_K(θ)` lie below the floor, and `P` lies in the fan `Υ = {p₂ ≥ 0}`. -/
theorem g107_sdiff_nicheI_eq (hsub : K ⊆ Hstrip) (htop : supportFn K (π / 2) = 1) :
    K \ Obtuse.nicheI θ K = K \ nicheθ θ θ K := by
  ext p
  simp only [mem_sdiff, Obtuse.nicheI, nicheθ, mem_iUnion, mem_inter_iff, fanθ_self,
    mem_ofPred_eq, exists_prop, not_exists, not_and]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun _ t ht hw => h t (Ioo_subset_Icc_self ht) hw⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun t ht hw => ?_⟩
    have hp1 : 0 ≤ p 1 := (hsub hp).1
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have := hw.2
      simp only [hpLt, mem_ofPred_eq, be_zero, inner_u_pi_div_two, htop, sub_self] at this
      linarith
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1
      have := hw.1
      simp only [hpLt, mem_ofPred_eq, al_self, inner_u_pi_div_two, htop, sub_self] at this
      linarith
    exact h hp1 t ⟨h0, h1⟩ hw

/-- As `t` runs over `[0, θ]`, the normals `α(t), β(t)` cover `J = [π/2 − θ, π/2 + θ]`: the outer
half-planes of the supporting hallways, cut by `P`, give back the cap. -/
theorem g107_iInter_halfPlanes (hK : Obtuse.IsCapI θ K) :
    Hstrip ∩ ⋂ t ∈ Icc 0 θ, (hpLe (al θ t) (supportFn K (al θ t)) ∩
      hpLe (be t) (supportFn K (be t))) = K := by
  conv_rhs => rw [hK.eq_iInter]
  congr 1
  ext p
  simp only [mem_iInter, mem_inter_iff, hpLe, mem_ofPred_eq, Obtuse.Jθ, mem_Icc]
  constructor
  · intro h ψ hψ
    rcases le_total ψ (π / 2) with hle | hle
    · have := (h (ψ - (π / 2 - θ)) ⟨by linarith [hψ.1], by linarith⟩).1
      simpa [al] using this
    · have := (h (ψ - π / 2) ⟨by linarith, by linarith [hψ.2]⟩).2
      simpa [be] using this
  · intro h t ht
    exact ⟨h _ ⟨by simp only [al]; linarith [ht.1], by simp only [al]; linarith [ht.2]⟩,
      h _ ⟨by simp only [be]; linarith [ht.1], by simp only [be]; linarith [ht.2]⟩⟩

section
variable (hs : sin θ ≠ 0) (hc : 1 + cos θ ≠ 0)
include hs hc

/-- For `q = q_K`, the two inequalities of `S(q)` at time `t` define `H_K(α(t)) ∩ H_K(β(t))`. -/
theorem lemma1074_halfPlanes {q : ℝ → ℝ²} {t : ℝ} (hq : q t = innerC θ K t) :
    {z : ℝ² | ⟪z - q t, u (al θ t)⟫ ≤ 1 ∧ ⟪z - q t, u (be t)⟫ ≤ 1} =
      hpLe (al θ t) (supportFn K (al θ t)) ∩ hpLe (be t) (supportFn K (be t)) := by
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, hpLe, inner_sub_left, hq, inner_innerC_u_al hs hc,
    inner_innerC_u_be hs hc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For `q = q_K`, the open wedge `W_q(t)` at the corner is the wedge `W_K(t)` of the supporting
hallway (Definition 2.4.1). -/
theorem lemma1074_wedge {q : ℝ → ℝ²} {t : ℝ} (hq : q t = innerC θ K t) :
    wedge θ q t = wedgeS θ K t := by
  ext z
  simp only [wedge, wedgeS, mem_ofPred_eq, mem_inter_iff, hpLt, inner_sub_left, hq,
    inner_innerC_u_al hs hc, inner_innerC_u_be hs hc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end

/-- **Lemma 10.7.4 (The sofa of a corner path).** If `q = q_K` (on `[0, θ]`) for a cap
`K` of Definition 4.1.2, then `S(q) = K ∖ N(K)`, with the niche `N(K) = ⋃_{0 ≤ t ≤ θ} W_K(t)` of
Definition 4.1.2. Valid for every `0 < θ < π`. -/
theorem lemma1074 (h0 : 0 < θ) (hπ : θ < π) (hK : Obtuse.IsCapI θ K) {q : ℝ → ℝ²}
    (hq : ∀ t ∈ Icc 0 θ, q t = innerC θ K t) : sofa θ q = K \ Obtuse.nicheI θ K := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have : -1 < cos θ := by
      rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    linarith
  have e : ∀ t ∈ Icc 0 θ,
      ({z : ℝ² | ⟪z - q t, u (al θ t)⟫ ≤ 1 ∧ ⟪z - q t, u (be t)⟫ ≤ 1} \ wedge θ q t) =
        (hpLe (al θ t) (supportFn K (al θ t)) ∩ hpLe (be t) (supportFn K (be t))) \
          wedgeS θ K t := fun t ht => by
    rw [lemma1074_halfPlanes hs hc (hq t ht), lemma1074_wedge hs hc (hq t ht)]
  rw [sofa, iInter₂_congr e]
  ext z
  have hm : z ∈ K ↔ z ∈ Hstrip ∧ ∀ t ∈ Icc 0 θ,
      z ∈ hpLe (al θ t) (supportFn K (al θ t)) ∩ hpLe (be t) (supportFn K (be t)) := by
    conv_lhs => rw [← g107_iInter_halfPlanes hK]
    simp only [mem_inter_iff, mem_iInter]
  simp only [mem_inter_iff, mem_iInter, mem_sdiff, Obtuse.nicheI, mem_iUnion, exists_prop,
    not_exists, not_and, hm]
  constructor
  · rintro ⟨hP, h⟩
    exact ⟨⟨hP, fun t ht => (h t ht).1⟩, fun t ht => (h t ht).2⟩
  · rintro ⟨⟨hP, h⟩, hn⟩
    exact ⟨hP, fun t ht => ⟨h t ht, hn t ht⟩⟩

/-- **Lemma 10.7.4** for the corner path itself: `S(q_K) = K ∖ N(K)`. -/
theorem lemma1074_innerC (h0 : 0 < θ) (hπ : θ < π) (hK : Obtuse.IsCapI θ K) :
    sofa θ (innerC θ K) = K \ Obtuse.nicheI θ K :=
  lemma1074 h0 hπ hK fun _ _ => rfl

/-- **Lemma 10.7.4** for the θ-caps of Chapters 8 and 10 (`0 < θ ≤ π/2`,
Definition 5.3.1, which are the caps of Definition 4.1.2 by the remark after it): if `q = q_K` on
`[0, θ]`, then `S(q) = K ∖ N(K)`, both for the niche of Definition 4.1.2 and for the truncated
niche of Definition 5.3.5 (`Acute.nicheθ θ θ K`). -/
theorem lemma1074_capθ (h0 : 0 < θ) (h1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) {q : ℝ → ℝ²}
    (hq : ∀ t ∈ Icc 0 θ, q t = innerC θ K t) :
    sofa θ q = K \ Obtuse.nicheI θ K ∧ sofa θ q = K \ nicheθ θ θ K := by
  have hKI := (isCapI_iff_isCapθ h0 h1).2 hK
  have e := lemma1074 h0 (by linarith [pi_pos]) hKI hq
  exact ⟨e, e.trans (g107_sdiff_nicheI_eq hKI.subset hKI.supp_top)⟩

end AngledSofa.Paper.G107
