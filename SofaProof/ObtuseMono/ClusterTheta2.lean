import SofaProof.ObtuseMono.Theta2Limit
import SofaProof.ObtuseFive.ExclZero
import SofaProof.ObtuseFive.ExclTheta2

/-!
# The limit points of the branch at `θ₂` (`ObtuseBranchClusterθ₂`)

Theorem 13.6.3(d): "At θ₂ there is no positive-length five-phase solution. The branch ends at
L = 0, ψ = θ₂ - φ, with (λ, φ) = (λ, t₁) of the three-phase sofa G_{θ₂}."  We prove that every
limit point of the branch constants as `θ ↑ θ₂` is `endX` (`obtuseBranchClusterθ₂_of`).

On `(θ₁, θ₂)` the branch constants are obtuse-type roots (`ObtuseParameters.after`), so a limit
point `(φ, ψ, λ)` gives a point `(θ₂, φ, ψ, λ)` of the closure of the obtuse-type roots.  As in
`ObtuseFive.rootsClosed_of_excl` (Section 16.4.3, "by the preceding bounds and boundary
exclusions"), the obtuse equations `(J_O, I, R)` and the relaxed bounds of Lemma 16.1.2
(`ObtuseFive.obtuse_relaxed`: `0 < u`, `0 < v - 1`, `0.19 u ≤ 24 L²`,
`v - 1 ≤ 3 L + 0.59 u L`) pass to the limit, which is at an angle of the strip
`[π/2, 2π/3)`, so all of them are continuous there.  Then:

* `φ = 0` is impossible (`u ≤ 0` at `φ = 0`, `ObtuseFive.Uf_edge_nonpos`);
* if `L > 0` the limit is an obtuse-type root at `θ₂`.  On the interface `ψ = θ₂/2` it is a
  Gerver match with `φ < ψ` (`ObtuseFive.gerverTypeMatch_half_iff`), excluded by
  `GerverNoneAtθ₂Strict`; for `ψ > θ₂/2` it is excluded by `ObtuseNoneAtθ₂Strict`, the
  obtuse half of "At θ₂ there is no positive-length five-phase solution";
* if `L = 0` the bounds force `u = 0`, `v = 1` (the regularized endpoint, Section 16.4.1), i.e.
  `f(φ) = τ`, `g(φ) = τ + s`.  Eliminating `λ` gives `F₂(θ₂, φ) = 0`
  (`ObtuseFive.F₂_eq_zero_of_uv`), so `φ = t₂(θ₂)` (`ObtuseFive.eq_tTwo`), which is the switching
  angle of `G_{θ₂}` (`t₂_eq_tTwo`), and `f(φ) = τ` gives `λ = lam3 θ₂ φ` (`lam3_of_fI`).

So `ObtuseBranchClusterθ₂` holds under two open exclusions at `θ₂` (Theorem 13.6.3(d),
Section 16.4.3): `GerverNoneAtθ₂Strict` (Gerver order) and `ObtuseNoneAtθ₂Strict` (obtuse
order, strictly past the interface).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology FivePhase FiveSofa
open ObtuseFive (AngStrip Uf Vf Lf JOf SO_facts SO_subset Uf_edge_nonpos obtuse_relaxed
  le_of_mem_closure_on eq_zero_of_mem_closure_on obtuseTypeMatch_iff gerverTypeMatch_half_iff
  F₂_eq_zero_of_uv eq_tTwo GerverNoneAtθ₂Strict)
open ThreePhaseMatch (tTwo)

/-- **Theorem 13.6.3(d), obtuse order** ("At θ₂ there is no positive-length five-phase
solution"; Section 16.4.3: "For the obtuse order, S is strictly increasing in L on [0, M]. ...
its value at zero is negative up to θ₂, where it vanishes"): at `θ₂` there is no obtuse-type
root strictly past the interface `ψ = θ₂/2` (open obligation; the interface itself is the
Gerver case `GerverNoneAtθ₂Strict`). -/
def ObtuseNoneAtθ₂Strict : Prop := ∀ φ ψ lam, θ₂ / 2 < ψ → ¬ ObtuseTypeRoot θ₂ φ ψ lam

/-- The switching angle of `G_{θ₂}` is the zero `t₂(θ₂)` of the trial switch `F₂(θ₂, ·)`. -/
theorem t₂_eq_tTwo : t₂ = tTwo θ₂ := by
  have h1 := ObtuseFive.pi_div_two_lt_θ₂'
  have h2 := ObtuseFive.θ₂_lt_pi'
  have hΓ : ThreePhaseMatch.Γ₂ θ₂ = 0 :=
    (ThreePhaseMatch.theta2_cond_iff h1 h2).1 ObtuseFive.theta2Spec_θ₂'.2
  have hsp : ThreePhaseSpec θ₂ (tTwo θ₂) :=
    (ThreePhaseMatch.spec_iff h1 h2).2 ⟨⟨ThreePhaseMatch.tTwo_pos h1 h2,
      ThreePhaseMatch.tTwo_lt_half h1 h2⟩, by rw [ThreePhaseMatch.Pm_tTwo h1 h2, hΓ, mul_zero]⟩
  exact (ThreePhaseMatch.existsUnique_of_obtuse h1 h2).unique
    (ThreePhaseMatch.threePhaseAngle_spec h1 h2) hsp

/-- Phase I through `f(φ) = τ` has `λ = lam3 θ φ`. -/
theorem lam3_of_fI {θ φ lam : ℝ} (hs : sin θ ≠ 0) (hφ : sin φ ≠ 0)
    (hf : fI θ lam φ = tan (θ / 2)) : lam3 θ φ = lam := by
  have hτ : tan (θ / 2) * sin θ = 1 - cos θ := FiveSofa.tau_eq hs
  have e : (1 + cos φ) / (2 * sin θ) * (2 * sin θ) = 1 + cos φ := by field_simp
  unfold fI at hf
  rw [lam3, div_eq_iff (by positivity)]
  linear_combination (-2 * sin θ) * hf + e - 2 * hτ

/-- **The limit points of the obtuse-type roots at `θ₂`**: a point `(θ₂, φ, ψ, λ)` of the
closure of the obtuse-type roots over `[π/2, θ₂)` is the regularized endpoint. -/
theorem endpoint_of_mem_closure (hGs : GerverNoneAtθ₂Strict) (hOs : ObtuseNoneAtθ₂Strict)
    {φ ψ lam : ℝ} (hO : ((θ₂, φ, ψ, lam) : ℝ × ℝ × ℝ × ℝ) ∈ closure ObtuseFive.SO) :
    ((φ, ψ, lam) : ℝ × ℝ × ℝ) = endX := by
  have hθ₀ : π / 2 ≤ θ₂ := ObtuseFive.pi_div_two_lt_θ₂'.le
  have hθ₁ : θ₂ < 2 * π / 3 := ObtuseFive.θ₂_lt_two_pi_div_three
  have hθS : θ₂ ∈ AngStrip := ⟨hθ₀, hθ₁⟩
  have hx : ((θ₂, φ, ψ, lam) : ℝ × ℝ × ℝ × ℝ) ∈ ObtuseFive.SQ := hθS
  have hπ : θ₂ < π := ObtuseFive.θ₂_lt_pi'
  have hs : sin θ₂ ≠ 0 := (ObtuseFive.sin_pos_strip hθS).ne'
  have hUc : ContinuousOn Uf ObtuseFive.SQ := ObtuseFive.continuousOn_Uf
  have hVc : ContinuousOn Vf ObtuseFive.SQ := ObtuseFive.continuousOn_Vf
  have hLc : ContinuousOn Lf ObtuseFive.SQ := ObtuseFive.continuous_Lf.continuousOn
  have hcl : ((θ₂, φ, ψ, lam) : ℝ × ℝ × ℝ × ℝ) ∈
      {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.1 / 2 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.1 - p.2.1} := by
    refine closure_minimal (s := ObtuseFive.SO)
      (t := {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.1 / 2 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.1 - p.2.1})
      (fun p hp => ⟨hp.2.1.le, hp.2.2.1, hp.2.2.2.1.le⟩) ?_ hO
    have c1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.1 := continuous_fst
    have c2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := by fun_prop
    have c3 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1 := by fun_prop
    exact (isClosed_le continuous_const c2).inter ((isClosed_le (c1.div_const 2) c3).inter
      (isClosed_le c3 (c1.sub c2)))
  obtain ⟨h0, h1, h2⟩ := hcl
  simp only at h0 h1 h2
  have hJ := eq_zero_of_mem_closure_on ObtuseFive.continuousOn_JOf SO_subset hx hO
    fun a ha => (SO_facts ha).1
  have hI := eq_zero_of_mem_closure_on ObtuseFive.continuousOn_MIOf SO_subset hx hO
    fun a ha => (SO_facts ha).2.1
  have hR := eq_zero_of_mem_closure_on ObtuseFive.continuousOn_MROf SO_subset hx hO
    fun a ha => (SO_facts ha).2.2.1
  have hU0 := le_of_mem_closure_on continuousOn_const hUc SO_subset hx hO
    fun a ha => (SO_facts ha).2.2.2.1.le
  have hV0 := le_of_mem_closure_on continuousOn_const hVc SO_subset hx hO
    fun a ha => (SO_facts ha).2.2.2.2.1.le
  have hUL := le_of_mem_closure_on (F := fun p => Uf p * 0.19) (G := fun p => 24 * Lf p ^ 2)
    (by fun_prop) (by fun_prop) SO_subset hx hO fun a ha => (SO_facts ha).2.2.2.2.2.1
  have hVL := le_of_mem_closure_on (F := Vf)
    (G := fun p => 3 * Lf p + Uf p * (0.59 * Lf p))
    hVc (by fun_prop) SO_subset hx hO fun a ha => (SO_facts ha).2.2.2.2.2.2
  simp only [Uf, Vf, Lf] at hU0 hV0 hUL hVL
  simp only at hI hR
  rcases h2.lt_or_eq with hψ | hψ
  · -- positive length: excluded
    exfalso
    rcases h0.lt_or_eq with hφ | hφ
    · have hM : obtuseTypeMatch θ₂ φ ψ lam :=
        (obtuseTypeMatch_iff hθ₀ hπ hφ.le (by linarith) h1 (by linarith)).mpr ⟨hJ, hI, hR⟩
      rcases h1.lt_or_eq with h1' | h1'
      · exact hOs φ ψ lam h1' ⟨hφ, h1, hψ, hM⟩
      · subst h1'
        exact hGs φ (θ₂ / 2) lam hφ (by linarith) le_rfl ((gerverTypeMatch_half_iff hs).mpr hM)
    · subst hφ
      obtain ⟨hu, -⟩ := obtuse_relaxed hθ₀ hθ₁ le_rfl h1 hψ hI hR
      linarith [Uf_edge_nonpos (lam := lam) hθS]
  · -- zero length: the regularized endpoint
    subst hψ
    have hL : θ₂ - (θ₂ - φ) - φ = 0 := by ring
    rw [hL] at hUL hVL
    have hU : (fI θ₂ lam φ - tan (θ₂ / 2)) / sin θ₂ = 0 := by nlinarith
    have hV : (gI θ₂ lam φ - tan (θ₂ / 2)) / sin θ₂ - 1 = 0 := by nlinarith
    have hf : fI θ₂ lam φ = tan (θ₂ / 2) := by
      rw [div_eq_zero_iff] at hU
      rcases hU with h | h
      · linarith
      · exact absurd h hs
    have hg : gI θ₂ lam φ = tan (θ₂ / 2) + sin θ₂ := by
      have : (gI θ₂ lam φ - tan (θ₂ / 2)) / sin θ₂ = 1 := by linarith
      rw [div_eq_one_iff_eq hs] at this
      linarith
    have hch : cos (θ₂ / 2) ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
    have hF := F₂_eq_zero_of_uv hs hch hf hg
    have hφt : φ = tTwo θ₂ :=
      eq_tTwo ObtuseFive.pi_div_two_lt_θ₂' hπ h0 (by linarith) hF
    have hφpos : 0 < φ := hφt ▸ ThreePhaseMatch.tTwo_pos ObtuseFive.pi_div_two_lt_θ₂' hπ
    have hsφ : sin φ ≠ 0 := (sin_pos_of_pos_of_lt_pi hφpos (by linarith [pi_pos])).ne'
    have hlam := lam3_of_fI hs hsφ hf
    rw [endX, t₂_eq_tTwo, ← hφt, hlam]

/-- **Theorem 13.6.3(a),(d) as a statement on limit points** (`ObtuseBranchClusterθ₂`), from
the two exclusions at `θ₂`. -/
theorem obtuseBranchClusterθ₂_of (po : ObtuseParameters) (hGs : GerverNoneAtθ₂Strict)
    (hOs : ObtuseNoneAtθ₂Strict) : ObtuseBranchClusterθ₂ := by
  rintro ⟨φ, ψ, lam⟩ ha
  refine endpoint_of_mem_closure hGs hOs ?_
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 ht
  have hU' : ∀ᶠ θ in 𝓝[<] θ₂, θ ∈ U := nhdsWithin_le_nhds hU
  have hI' : ∀ᶠ θ in 𝓝[<] θ₂, θ ∈ Ioo θ₁ θ₂ := Ioo_mem_nhdsLT po.order.2.1
  have hev : ∀ᶠ θ in 𝓝[<] θ₂, θ ∈ U ∧ θ ∈ Ioo θ₁ θ₂ := hU'.and hI'
  obtain ⟨θ, hθV, hθU, hθI⟩ :=
    ((mapClusterPt_iff_frequently.1 ha V hV).and_eventually hev).exists
  refine ⟨(θ, obtuseFivePhaseConstants θ), hUV ⟨hθU, hθV⟩, ?_⟩
  have hθ' : θ ∈ Ioo (π / 2) θ₂ := ⟨po.order.1.trans hθI.1, hθI.2⟩
  have hψ := po.after θ hθI
  refine ⟨⟨hθ'.1.le, hθ'.2⟩, ?_⟩
  rcases obtuseTriple_branch po hθ' with h | h
  · exact absurd h.2.2.1 (by simp only; linarith)
  · exact h

/-- **The end point of the branch at `θ₂`** (Theorem 13.6.3(a),(d), `ObtuseBranchEndθ₂`), by
compactness (`obtuseBranchEnd_of_cluster`). -/
theorem obtuseBranchEndθ₂_of (po : ObtuseParameters) (hGs : GerverNoneAtθ₂Strict)
    (hOs : ObtuseNoneAtθ₂Strict) : ObtuseBranchEndθ₂ :=
  obtuseBranchEnd_of_cluster po (obtuseBranchClusterθ₂_of po hGs hOs)

end AngledSofa.ObtuseMono
