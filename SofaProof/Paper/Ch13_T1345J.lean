import SofaProof.Paper.Ch13_T1345Full
import SofaProof.Paper.Ch13_T1354Jordan
import SofaProof.Paper.Ch13_T1345
import SofaProof.Obtuse.PatternI.W2092GRegThree

/-!
# Theorem 13.4.5 and Theorem 13.6.1(d), with the set `S` of Definition 13.3.4 as printed

`theorem_13_4_5_full` (`Ch13_T1345Full.lean`) concludes about `Valid3.sofa`, in which `N ∪ b°`
is described height by height.  Here the conclusion is about the set `S` of Definition 13.3.4
as printed, `P1335.sofaJ θ t₁ (θ - t₁) f = K \ (N ∪ b°)` with `N` the interior of the Jordan
curve `Σ ∪ b` (the union of the bounded components of `ℝ² \ (Σ ∪ b)`, `P1335.insideOf`).

The proof applies Proposition 13.3.5 (`P1335.proposition_13_3_5_jordan`) to the balanced datum
of Lemma 13.4.4 (`ThreeSofa.Hyp.balancedDatum`), with:

* `ρ_β ≥ 0` on the table (13.3) and `ℓ > 0` from `theorem_13_4_5_full`;
* (N1) in the literal form `P1335.N1` of Definition 13.3.4: `Σ` is a simple arc in the sense
  `P1335.SimpleSigma` (each of the three pieces is injective, consecutive pieces meet only at
  the junctions, the tails are disjoint; `Hyp.simpleSigma3`), and the rectangle clause;
* (N2) in the form `P1335.N2` (from `Hyp.sigma_not_wedge`);
* `P1335.HeightGraph` (`E_D₂` strictly increasing on `[0, ψ]`, `q₂` strictly decreasing on
  `[θ/2, θ - t₁]`), which holds for the three-phase datum (`ey_strictMono`, `qy_strictAnti`).

It also proves `sofaJ = Valid3.sofa` (`Hyp.sofaJ_eq_sofa3`), so the height-by-height set of
`theorem_13_4_5_full` is the printed `S`.

`theorem_13_6_1_d_jordan` gives Theorem 13.6.1(d) on the printed range `[θ₂, θ₃]` with
`G_θ := S` the printed set, and proves that it is the specification's `threePhaseSofa θ t₁`
there (through the swept-niche identity `Hyp.sweptNiche_nn`, valid since `G(0) ≥ 0` on
`[θ₂, θ₃]`, and `Hyp.sofa_eq_cap_sdiff`).
-/

noncomputable section

namespace AngledSofa.ThreeSofa.Valid3

open Real Set Filter Topology MeasureTheory Bornology
open AngledSofa.FiveSofa (pt pt_zero pt_one)
open AngledSofa.ObtuseMono (rhoB)

set_option linter.unusedSectionVars false

/-- The arc `Σ` of `Valid3` is the arc `Σ` of Definition 13.3.4 (`P1335.sigma`) for the
three-phase datum `(f; t₁, θ - t₁)`. -/
theorem p1335_sigma_eq (θ t₁ : ℝ) :
    Ch13.P1335.sigma θ t₁ (θ - t₁) (threePhaseArm θ t₁) = sigma θ t₁ := by
  rw [Ch13.P1335.sigma, sub_sub_cancel]; rfl

namespace Hyp

variable {θ t₁ : ℝ} (H : ThreeSofa.Hyp θ t₁) (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1)
  (h2 : T2 θ t₁)
include H h1 h1' h2

omit h1' h2 in
/-- `q₂` rises strictly on the left half `[t₁, θ/2]` of the core. -/
theorem qy_strictMono_left3 : StrictMonoOn (qy θ t₁) (Icc t₁ (θ / 2)) := fun a ha b hb hab => by
  have := (H.qy_strictAnti h1) (a := θ - b) (b := θ - a) ⟨by linarith [hb.2], by linarith [hb.1]⟩
    ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
  rwa [H.qy_sym, H.qy_sym] at this

/-- The right half of the core, after the apex, lies strictly left of the axis `x = x₀`. -/
theorem qx_lt_x0_right3 {κ : ℝ} (hκ : κ ∈ Ioc (θ / 2) (θ - t₁)) : qx θ t₁ κ < x0 θ t₁ := by
  have hm : θ / 2 ∈ Icc (θ / 2) (θ - t₁) := ⟨le_rfl, by linarith [H.t1_lt]⟩
  have hκ' : κ ∈ Icc (θ / 2) (θ - t₁) := ⟨hκ.1.le, hκ.2⟩
  rw [← Ln_of_core H h1 h1' h2 hκ']
  exact Ln_lt_x0 H h1 h1' h2 ⟨(qy_mem H h1 h1' h2 hκ').1, (H.qy_strictAnti h1) hm hκ' hκ.1⟩

/-- The left half of the core, before the apex, lies strictly right of the axis `x = x₀`. -/
theorem x0_lt_qx_left3 {κ : ℝ} (hκ : κ ∈ Ico t₁ (θ / 2)) : x0 θ t₁ < qx θ t₁ κ := by
  have h := qx_lt_x0_right3 H h1 h1' h2 (κ := θ - κ) ⟨by linarith [hκ.2], by linarith [hκ.1]⟩
  have e := H.qx_sym (θ - κ)
  rw [sub_sub_cancel] at e
  linarith

/-- **(N1), simplicity of `Σ`**, in the literal form `P1335.SimpleSigma` of Definition 13.3.4,
for the three-phase datum `(f; t₁, θ - t₁)`. -/
theorem simpleSigma3 : Ch13.P1335.SimpleSigma θ t₁ (θ - t₁) (threePhaseArm θ t₁) := by
  have hψ := H.psi_pos
  have ht := H.t1_lt
  have ht0 := H.t1_pos
  have hD : ∀ x ∈ Icc 0 (θ - t₁), FiveSofa.ED1 θ (threePhaseArm θ t₁) x = ex θ t₁ x ∧
      FiveSofa.ED2 θ (threePhaseArm θ t₁) x = ey θ t₁ x := fun x hx =>
    ⟨ED1_eq H hx.1 hx.2, ED2_eq H hx.1 hx.2⟩
  have hB : ∀ s ∈ Icc t₁ θ,
      FiveSofa.EB1 θ (threePhaseArm θ t₁) s = 2 * x0 θ t₁ - ex θ t₁ (θ - s) ∧
      FiveSofa.EB2 θ (threePhaseArm θ t₁) s = ey θ t₁ (θ - s) := fun s hs =>
    pt_eq_pt.1 (ebP_eq H hs.1 hs.2)
  have hey := H.ey_strictMono h1 h1' h2
  have hanti := H.qy_strictAnti h1
  have hmono := qy_strictMono_left3 H h1
  have hexlt : ∀ x ∈ Icc 0 (θ - t₁), ex θ t₁ x < x0 θ t₁ := fun x hx => ex_lt_x0 H h1 h1' h2 hx
  have hR : ∀ κ ∈ Ioc (θ / 2) (θ - t₁), qx θ t₁ κ < x0 θ t₁ := fun κ hκ =>
    qx_lt_x0_right3 H h1 h1' h2 hκ
  have hL : ∀ κ ∈ Ico t₁ (θ / 2), x0 θ t₁ < qx θ t₁ κ := fun κ hκ =>
    x0_lt_qx_left3 H h1 h1' h2 hκ
  have hM := H.qx_half
  have hψm : θ - t₁ ∈ Icc 0 (θ - t₁) := ⟨hψ.le, le_rfl⟩
  -- a point of the `D`-tail on the core is the junction
  have hDQ : ∀ x ∈ Icc 0 (θ - t₁), ∀ t ∈ Icc t₁ (θ - t₁), ex θ t₁ x = qx θ t₁ t →
      ey θ t₁ x = qy θ t₁ t → x = θ - t₁ ∧ t = θ - t₁ := by
    intro x hx t ht' e1 e2
    have ht2 : θ / 2 < t := by
      by_contra hc
      push Not at hc
      rcases eq_or_lt_of_le hc with e | e
      · rw [e, hM] at e1; linarith [hexlt x hx]
      · linarith [hL t ⟨ht'.1, e⟩, hexlt x hx]
    have hq : qy θ t₁ (θ - t₁) ≤ qy θ t₁ t :=
      hanti.antitoneOn ⟨ht2.le, ht'.2⟩ ⟨by linarith, le_rfl⟩ ht'.2
    have he : ey θ t₁ x ≤ ey θ t₁ (θ - t₁) := hey.monotoneOn hx hψm hx.2
    rw [H.qy_psi] at hq
    have e3 : ey θ t₁ x = ey θ t₁ (θ - t₁) := le_antisymm he (e2 ▸ hq)
    refine ⟨hey.injOn hx hψm e3, hanti.injOn ⟨ht2.le, ht'.2⟩ ⟨by linarith, le_rfl⟩ ?_⟩
    rw [← e2, e3, H.qy_psi]
  unfold Ch13.P1335.SimpleSigma
  rw [sub_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the `D`-tail is injective
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    rw [(hD x hx).2, (hD y hy).2] at hxy
    exact hey.injOn hx hy hxy.2
  · -- the core is injective
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨e1, e2⟩ := hxy
    change qx θ t₁ x = qx θ t₁ y at e1
    change qy θ t₁ x = qy θ t₁ y at e2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;>
      rcases lt_trichotomy x (θ / 2) with a | a | a <;>
      rcases lt_trichotomy y (θ / 2) with b | b | b
    all_goals first
      | linarith
      | (have := hmono ⟨hx.1, by linarith⟩ ⟨hy.1, by linarith⟩ hlt; linarith)
      | (have := hmono ⟨hy.1, by linarith⟩ ⟨hx.1, by linarith⟩ hlt; linarith)
      | (have := hanti ⟨by linarith, hx.2⟩ ⟨by linarith, hy.2⟩ hlt; linarith)
      | (have := hanti ⟨by linarith, hy.2⟩ ⟨by linarith, hx.2⟩ hlt; linarith)
      | (have := hL x ⟨hx.1, a⟩; have := hR y ⟨b, hy.2⟩; linarith)
      | (have := hL y ⟨hy.1, b⟩; have := hR x ⟨a, hx.2⟩; linarith)
  · -- the `B`-tail is injective
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    rw [(hB x hx).2, (hB y hy).2] at hxy
    have := hey.injOn ⟨by linarith [hx.2], by linarith [hx.1]⟩
      ⟨by linarith [hy.2], by linarith [hy.1]⟩ hxy.2
    linarith
  · -- the junction `E_D(ψ) = q(θ - φ)`
    rw [(hD _ hψm).1, (hD _ hψm).2]
    exact Prod.ext H.qx_psi.symm H.qy_psi.symm
  · -- the junction `E_B(θ - ψ) = q(φ)`
    rw [(hB t₁ ⟨le_rfl, by linarith⟩).1, (hB t₁ ⟨le_rfl, by linarith⟩).2]
    have e1 := H.qx_sym t₁
    have e2 := H.qy_sym t₁
    rw [H.qx_psi] at e1
    rw [H.qy_psi] at e2
    refine Prod.ext ?_ e2
    change 2 * x0 θ t₁ - ex θ t₁ (θ - t₁) = qx θ t₁ t₁
    linarith
  · -- `E_D(x) = q(t)` only at the junction
    intro x hx t ht' h
    simp only [Prod.mk.injEq] at h
    rw [(hD x hx).1, (hD x hx).2] at h
    exact hDQ x hx t ht' h.1 h.2
  · -- `E_B(x) = q(t)` only at the junction
    intro x hx t ht' h
    simp only [Prod.mk.injEq] at h
    rw [(hB x hx).1, (hB x hx).2] at h
    have e1 := H.qx_sym t
    have e2 := H.qy_sym t
    have k := hDQ (θ - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (θ - t)
      ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      (by have h1e : 2 * x0 θ t₁ - ex θ t₁ (θ - x) = qx θ t₁ t := h.1; linarith)
      (by rw [e2]; exact h.2)
    constructor <;> linarith [k.1, k.2]
  · -- the two tails are disjoint
    intro x hx y hy h
    simp only [Prod.mk.injEq] at h
    rw [(hD x hx).1, (hB y hy).1] at h
    have := hexlt x hx
    have := hexlt (θ - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    linarith [h.1]

/-- `ρ_β ≥ 0` on the table (13.3), for `0 < t < θ`. -/
theorem rhoB_nonneg3 :
    ∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ t₁ (θ - t₁) (threePhaseArm θ t₁) t := by
  intro t ht
  rcases le_or_gt t (θ - t₁) with h | h
  · rw [rhoB_eq_rho H ⟨ht.1.le, h⟩]
    have hm := H.rho_mem h1 h1' h2 h
    linarith [hm.1]
  · rw [H.balancedDatum.rhoB_V h]

/-- **`P1335.HeightGraph`** for the three-phase datum. -/
theorem heightGraph3 : Ch13.P1335.HeightGraph θ t₁ (θ - t₁) (threePhaseArm θ t₁) := by
  refine ⟨fun a ha b hb hab => ?_, H.qy_strictAnti h1⟩
  rw [ED2_eq H ha.1 ha.2, ED2_eq H hb.1 hb.2]
  exact H.ey_strictMono h1 h1' h2 ha hb hab

/-- **The height-by-height set is the printed `S`**: under the hypotheses of Proposition 13.3.5
for the three-phase datum, `P1335.sofa = Valid3.sofa`. -/
theorem p1335_sofa_eq3
    (P : Ch13.P1335.Hyp θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t₁ (θ - t₁) {t₁, θ - t₁}) :
    Ch13.P1335.sofa θ t₁ (θ - t₁) (threePhaseArm θ t₁) = sofa θ t₁ := by
  have hM : FiveSofa.Mid θ (threePhaseArm θ t₁) = 2 * x0 θ t₁ := by rw [P.Mid_eq, x0_eq H]
  have hσ : ∀ y ∈ Icc 0 (Hn θ t₁),
      FiveSofa.SigmaData.σL θ (threePhaseArm θ t₁) t₁ (θ - t₁) y = Ln θ t₁ y := by
    intro y hy
    rcases P.σL_cases hy with ⟨x, hx, e, e'⟩ | ⟨x, hx, e, e'⟩
    · rw [e, ← e', ED1_eq H hx.1 hx.2, ED2_eq H hx.1 hx.2, Ln_of_tail H h1 h1' h2 hx]
    · rw [e, ← e']; exact (Ln_of_core H h1 h1' h2 hx).symm
  unfold Ch13.P1335.sofa Ch13.P1335.niche sofa
  rw [hM]
  congr 1
  ext p
  simp only [Obtuse.PatternI.nicheOf, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, c, d⟩
    have e : FiveSofa.SigmaData.σL θ (threePhaseArm θ t₁) t₁ (θ - t₁) (p 1) = Ln θ t₁ (p 1) :=
      hσ _ ⟨a, b.le⟩
    exact ⟨a, b, e ▸ c, e ▸ d⟩
  · rintro ⟨a, b, c, d⟩
    have e : FiveSofa.SigmaData.σL θ (threePhaseArm θ t₁) t₁ (θ - t₁) (p 1) = Ln θ t₁ (p 1) :=
      hσ _ ⟨a, b.le⟩
    exact ⟨a, b, e ▸ c, e ▸ d⟩

end Hyp

/-- **Theorem 13.4.5 (Three-phase validity), with `S` as printed.** Let `π/2 < θ < π` and let
`t₁ ∈ (0, θ/2)` solve (13.11) (`ThreePhaseSpec θ t₁`).  Assume (T1), (T2), (T3).  Write
`f = threePhaseArm θ t₁`, `ψ = θ - t₁`.  Then:

1. `(f; t₁, ψ)` is a balanced datum (Lemma 13.4.4);
2. `ρ_β ≥ 0`: on the table (13.3) for `0 < t < θ`, and `0 ≤ ρ_β ≤ 1` off the breaks;
3. `ℓ = ∫₀^θ ρ_β cos > 0`;
4. (N1) and (N2) of Definition 13.3.4, in the literal forms `P1335.N1` (`Σ` a simple arc, and
   `Σ \ {E_D(0), E_B(θ)} ⊂ (x₀ - ℓ, x₀ + ℓ) × (0, 1)`) and `P1335.N2`;
5. the set `S = K \ (N ∪ b°)` of Definition 13.3.4, with `N` the interior of the Jordan curve
   `Σ ∪ b` (`P1335.sofaJ`), is a pattern-I moving sofa (nonempty, compact, connected, in the
   strip, inside every hallway position `L_t(y(t))` with `y` continuous and
   `y₂(0) = y₂(θ) = 1`, and a moving sofa of the specification along `pathOfArm θ f`), of area
   (13.4) `∫₀^θ ρ_β (1 + cos t) dt = threePhaseArea θ t₁`; the full conclusion of
   Proposition 13.3.5 with the Jordan-domain clause (`P1335.JordanAssembly`) also holds;
6. `S` equals the height-by-height set `Valid3.sofa θ t₁` of `theorem_13_4_5_full`.

No sign of `G(0)` is assumed (Remark 13.4.6). -/
theorem theorem_13_4_5_jordan {θ t₁ : ℝ} (hθ : π / 2 < θ) (hθ' : θ < π)
    (hs : ThreePhaseSpec θ t₁) (hT1 : T1 θ t₁) (hT2 : T2 θ t₁) (hT3 : T3 θ t₁) :
    -- Lemma 13.4.4: a balanced datum
    Ch13.BalancedDatum θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t₁ (θ - t₁) {t₁, θ - t₁} ∧
    -- `ρ_β ≥ 0`
    (∀ t ∈ Ioo 0 θ, 0 ≤ rhoB θ t₁ (θ - t₁) (threePhaseArm θ t₁) t) ∧
    (∀ r ∈ Ioo 0 θ, r ≠ t₁ → r ≠ θ - t₁ →
      0 ≤ Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r ∧
        Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) r ≤ 1) ∧
    -- `ℓ > 0`
    0 < ∫ t in (0 : ℝ)..θ, Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t * cos t ∧
    -- (N1) and (N2) of Definition 13.3.4
    Ch13.P1335.N1 θ t₁ (θ - t₁) (threePhaseArm θ t₁) (armDeriv3 θ t₁) ∧
    Ch13.P1335.N2 θ t₁ (θ - t₁) (threePhaseArm θ t₁) ∧
    -- Proposition 13.3.5 with the Jordan-domain clause
    Ch13.P1335.JordanAssembly θ t₁ (θ - t₁) (threePhaseArm θ t₁) (armDeriv3 θ t₁) ∧
    -- `S` (Definition 13.3.4, `N` the interior of the Jordan curve `Σ ∪ b`) is a pattern-I
    -- moving sofa
    ((Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁)).Nonempty ∧
      IsCompact (Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁)) ∧
      IsConnected (Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁)) ∧
      Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁) ⊆ Sofa.Hstrip ∧
      ContinuousOn (outerCorner θ (threePhaseArm θ t₁)) (Icc 0 θ) ∧
      outerCorner θ (threePhaseArm θ t₁) 0 1 = 1 ∧ outerCorner θ (threePhaseArm θ t₁) θ 1 = 1 ∧
      (∀ t ∈ Icc 0 θ, Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁) ⊆
        Acute.hallAt θ t (outerCorner θ (threePhaseArm θ t₁) t)) ∧
      IsMovingSofa θ (Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁)) fun t =>
        (rotateTranslate ↑((t : ℝ) * θ : ℝ)
          (pathOfArm θ (threePhaseArm θ t₁) ((t : ℝ) * θ))).symm) ∧
    -- its area (13.4)
    volume (Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁)) = ENNReal.ofReal
      (∫ t in (0 : ℝ)..θ, Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t * (1 + cos t)) ∧
    ∫ t in (0 : ℝ)..θ, Ch13.rhoBeta θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t * (1 + cos t) =
      threePhaseArea θ t₁ ∧
    -- `S` is the height-by-height set of `theorem_13_4_5_full`
    Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁) = sofa θ t₁ := by
  have H : ThreeSofa.Hyp θ t₁ := ⟨hθ, hθ', hs⟩
  obtain ⟨h1, h1'⟩ := hT1
  obtain ⟨-, hρ01, hℓ, -, -, hrect, hN2, -, -, harea⟩ :=
    theorem_13_4_5_full hθ hθ' hs ⟨h1, h1'⟩ hT2 hT3
  have D := H.balancedDatum
  have hρ := Hyp.rhoB_nonneg3 H h1 h1' hT2
  have n1 : Ch13.P1335.N1 θ t₁ (θ - t₁) (threePhaseArm θ t₁) (armDeriv3 θ t₁) := by
    refine ⟨Hyp.simpleSigma3 H h1 h1' hT2, fun p hp h0 hθp => ?_⟩
    rw [p1335_sigma_eq] at hp
    exact hrect p hp h0 hθp
  have n2 : Ch13.P1335.N2 θ t₁ (θ - t₁) (threePhaseArm θ t₁) := by
    intro t ht p hp
    rw [p1335_sigma_eq] at hp
    exact hN2 p hp t (Ioo_subset_Icc_self ht)
  have hg := Hyp.heightGraph3 H h1 h1' hT2
  have J := Ch13.P1335.jordanAssembly_of D hρ hℓ n1 n2 hg
  have P : Ch13.P1335.Hyp θ (threePhaseArm θ t₁) (armDeriv3 θ t₁) t₁ (θ - t₁) {t₁, θ - t₁} :=
    ⟨D, hρ, hℓ, n1, n2, hg⟩
  have hJS : Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁) = sofa θ t₁ := by
    rw [J.2.2.2.2.1]; exact Hyp.p1335_sofa_eq3 H h1 h1' hT2 P
  have J' := J
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hne, hcpt, hconn, -, hstrip, hcont, hy0, hyθ,
    hhall, hmov, hvol⟩ := J'
  exact ⟨D, hρ, hρ01, hℓ, n1, n2, J, ⟨hne, hcpt, hconn, hstrip, hcont, hy0, hyθ, hhall, hmov⟩,
    hvol, harea, hJS⟩

/-- **Theorem 13.6.1(d), with `G_θ := S` as printed.**  For every `θ ∈ [θ₂, θ₃]` and the
solution `t₁` of (13.11), (T1), (T2) and (T3) of Theorem 13.4.5 hold; hence the three-phase set
`G_θ := S` of Definition 13.3.4 (`P1335.sofaJ`, `N` the interior of the Jordan curve `Σ ∪ b`) is
a pattern-I moving sofa with `|G_θ|` given by (13.4) (`threePhaseArea θ t₁`).  Moreover `S` is
the specification's three-phase set `threePhaseSofa θ t₁` there. -/
theorem theorem_13_6_1_d_jordan :
    ∀ θ t₁ : ℝ, θ₂ ≤ θ → θ ≤ Theta3.θ₃ → ThreePhaseSpec θ t₁ →
      T1 θ t₁ ∧ T2 θ t₁ ∧ T3 θ t₁ ∧
      Ch13.P1335.JordanAssembly θ t₁ (θ - t₁) (threePhaseArm θ t₁) (armDeriv3 θ t₁) ∧
      ((Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁)).Nonempty ∧
        IsCompact (Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁)) ∧
        IsConnected (Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁)) ∧
        Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁) ⊆ Sofa.Hstrip ∧
        ContinuousOn (outerCorner θ (threePhaseArm θ t₁)) (Icc 0 θ) ∧
        outerCorner θ (threePhaseArm θ t₁) 0 1 = 1 ∧ outerCorner θ (threePhaseArm θ t₁) θ 1 = 1 ∧
        (∀ t ∈ Icc 0 θ, Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁) ⊆
          Acute.hallAt θ t (outerCorner θ (threePhaseArm θ t₁) t)) ∧
        IsMovingSofa θ (Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁)) fun t =>
          (rotateTranslate ↑((t : ℝ) * θ : ℝ)
            (pathOfArm θ (threePhaseArm θ t₁) ((t : ℝ) * θ))).symm) ∧
      volume (Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁)) =
        ENNReal.ofReal (threePhaseArea θ t₁) ∧
      Ch13.P1335.sofaJ θ t₁ (θ - t₁) (threePhaseArm θ t₁) = threePhaseSofa θ t₁ := by
  intro θ t₁ h2 h3 hs
  obtain ⟨hT1, hT2, hT3, -⟩ := ThreeSofa.theorem_13_6_1_d θ t₁ h2 h3 hs
  obtain ⟨hgt, hlt, -⟩ := mem_threePhaseRange_bounds (ThreeSofa.mem_range_of_le_θ₃ h2 h3)
  have H : ThreeSofa.Hyp θ t₁ := ⟨hgt, hlt, hs⟩
  obtain ⟨-, -, -, -, -, -, J, hpat, hvol, harea, hJS⟩ :=
    theorem_13_4_5_jordan hgt hlt hs hT1 hT2 hT3
  have hN := H.sweptNiche_nn hT1.1 (ThreeSofa.G0_nonneg_of_le_θ₃ h2 h3 hs) hT1.2 hT2
  refine ⟨hT1, hT2, hT3, J, hpat, by rw [hvol, harea], ?_⟩
  rw [hJS]
  exact (H.sofa_eq_cap_sdiff hT1.1 hT1.2 hT2 hN).symm

end AngledSofa.ThreeSofa.Valid3
