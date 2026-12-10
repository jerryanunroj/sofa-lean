import SofaProof.ObtuseFive.RootsClosedRed
import SofaProof.ObtuseFive.LamBound

/-!
# `LateObtuse` from the absence of Gerver matches at `θ₂` (Section 16.4.3)

Section 16.4.3: "Compactness now excludes Gerver solutions immediately to the right [of `θ₁`],
hence all the way to `θ₂`" and "At `θ₂` only the regularized zero remains".  We reduce
`LateObtuse` (some angle below `θ₂` has only obtuse-type roots) to the statement
`GerverNoneAtθ₂` that there is no Gerver match at `θ₂` itself: if every angle below `θ₂` had a
root with `ψ ≤ θ / 2`, a limit of such roots would be a relaxed Gerver match at `θ₂`, and every
edge of the closed triangle is excluded as in `rootsClosed_of_excl`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology
open AngledSofa.FivePhase

/-- **Section 16.4.3**: at `θ₂` there is no Gerver match with `0 < φ ≤ ψ ≤ θ / 2`. -/
def GerverNoneAtθ₂ : Prop :=
  ∀ φ ψ lam, 0 < φ → φ ≤ ψ → ψ ≤ θ₂ / 2 → ¬ gerverTypeMatch θ₂ φ ψ lam

/-- The roots on `[π/2, θ₂)` with `ψ ≤ θ / 2`. -/
def SL : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ico (π / 2) θ₂ ∧ obtuseTriple p.1 p.2 ∧ p.2.2.1 ≤ p.1 / 2}

theorem SL_subset : SL ⊆ SQ := fun p hp => ⟨hp.1.1, hp.1.2.trans θ₂_lt_two_pi_div_three⟩

theorem SL_facts {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ SL) :
    JG p = 0 ∧ MIG p = 0 ∧ MRG p = 0 ∧ 0 < Uf p ∧ 0 < Vf p ∧
      Uf p * 0.19 ≤ 24 * Lf p ^ 2 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 := by
  obtain ⟨hθ, hr, hψ⟩ := hp
  rcases hr with hG | hO
  · have hG' : p ∈ SG := ⟨hθ, hG⟩
    obtain ⟨a, b, c, d, e, f⟩ := SG_facts hG'
    exact ⟨a, b, c, d, e, by nlinarith, hG.1.le, hG.2.1.le⟩
  · have hO' : p ∈ SO := ⟨hθ, hO⟩
    obtain ⟨-, -, -, d, e, f, -⟩ := SO_facts hO'
    obtain ⟨θ, φ, ψ, lam⟩ := p
    simp only at hθ hψ hO d e f ⊢
    obtain ⟨hφ, h1, h2, hM⟩ := hO
    have e1 : ψ = θ / 2 := le_antisymm hψ h1
    subst e1
    have hs : sin θ ≠ 0 :=
      (sin_pos_strip ⟨hθ.1, hθ.2.trans θ₂_lt_two_pi_div_three⟩).ne'
    obtain ⟨hJ, hM'⟩ := (gerverTypeMatch_half_iff hs).mpr hM
    obtain ⟨hI, hR⟩ :=
      (matching_iff hs (by linarith) (continuous_fivePhaseArm (by linarith) (by linarith) hJ)).mp
        hM'
    obtain ⟨m1, m2⟩ := moments_eq_split hφ.le (by linarith) le_rfl hJ
    exact ⟨sub_eq_zero.mpr hJ, m1 ▸ hI, m2 ▸ hR, d, e, f, hφ.le, by linarith⟩

set_option maxHeartbeats 1000000 in
/-- **`LateObtuse` from `GerverNoneAtθ₂`** (Section 16.4.3), by compactness. -/
theorem lateObtuse_of (hN : GerverNoneAtθ₂) : LateObtuse := by
  by_contra hcon
  have hall : ∀ θ ∈ Ioo (π / 2) θ₂, ∃ c, obtuseTriple θ c ∧ c.2.1 ≤ θ / 2 := by
    intro θ hθ
    by_contra h
    push Not at h
    exact hcon ⟨θ, hθ, h⟩
  have hπ2 := pi_div_two_lt_θ₂'
  set t : ℕ → ℝ := fun n => θ₂ - (θ₂ - π / 2) / (n + 2) with ht
  have htmem : ∀ n, t n ∈ Ioo (π / 2) θ₂ := by
    intro n
    have h2 : (0 : ℝ) < n + 2 := by positivity
    have hq : 0 < (θ₂ - π / 2) / (n + 2) := div_pos (by linarith) h2
    have hq' : (θ₂ - π / 2) / (n + 2) < θ₂ - π / 2 := by
      rw [div_lt_iff₀ h2]
      have : (1 : ℝ) < n + 2 := by have := n.cast_nonneg (α := ℝ); linarith
      nlinarith
    exact ⟨by simp only [ht]; linarith, by simp only [ht]; linarith⟩
  have htlim : Tendsto t atTop (𝓝 θ₂) := by
    have h1 : Tendsto (fun n : ℕ => (θ₂ - π / 2) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have := tendsto_const_div_atTop_nhds_zero_nat (θ₂ - π / 2)
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      exact Tendsto.div_atTop tendsto_const_nhds h2
    have := (tendsto_const_nhds (x := θ₂)).sub h1
    simpa using this
  choose c hc using fun n => hall (t n) (htmem n)
  set x : ℕ → ℝ × ℝ × ℝ × ℝ := fun n => (t n, c n) with hx
  have hxSL : ∀ n, x n ∈ SL := fun n =>
    ⟨Ioo_subset_Ico_self (htmem n), (hc n).1, (hc n).2⟩
  set K : Set (ℝ × ℝ × ℝ × ℝ) :=
    Icc (π / 2) θ₂ ×ˢ (Icc 0 π ×ˢ (Icc 0 π ×ˢ Icc (-2) 3000)) with hK
  have hKc : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hxK : ∀ n, x n ∈ K := by
    intro n
    have hθn := htmem n
    have hθπ : t n < π := hθn.2.trans θ₂_lt_pi'
    obtain ⟨b1, b2, b3, b4⟩ := obtuseTriple_bounds (hc n).1
    obtain ⟨l1, l2⟩ := lamBoundsWeak (t n) (Ioo_subset_Ico_self hθn) (c n) (hc n).1
    exact ⟨⟨hθn.1.le, hθn.2.le⟩, ⟨b1.le, by linarith⟩, ⟨b3.le, by linarith⟩, ⟨l1, l2⟩⟩
  obtain ⟨a, -, σ, hσ, hlim⟩ := hKc.tendsto_subseq hxK
  have ha1 : a.1 = θ₂ := by
    have h1 : Tendsto (fun n => (x (σ n)).1) atTop (𝓝 a.1) :=
      (continuous_fst.tendsto a).comp hlim
    have h2 : Tendsto (fun n => (x (σ n)).1) atTop (𝓝 θ₂) := htlim.comp hσ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have haSL : a ∈ closure SL :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hxSL (σ n))
  obtain ⟨θ, φ, ψ, lam⟩ := a
  simp only at ha1
  subst ha1
  have hθ₁ : θ₂ < 2 * π / 3 := θ₂_lt_two_pi_div_three
  have hθS : θ₂ ∈ AngStrip := ⟨hπ2.le, hθ₁⟩
  have hxa : ((θ₂, φ, ψ, lam) : ℝ × ℝ × ℝ × ℝ) ∈ SQ := hθS
  have hπ : θ₂ < π := θ₂_lt_pi'
  have hs : sin θ₂ ≠ 0 := (sin_pos_strip hθS).ne'
  have hcl : ((θ₂, φ, ψ, lam) : ℝ × ℝ × ℝ × ℝ) ∈
      {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.1 / 2} := by
    refine closure_minimal (s := SL)
      (t := {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.1 / 2})
      (fun p hp => ⟨(SL_facts hp).2.2.2.2.2.2.1, (SL_facts hp).2.2.2.2.2.2.2, hp.2.2⟩) ?_ haSL
    have c1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.1 := continuous_fst
    have c2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := by fun_prop
    have c3 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1 := by fun_prop
    exact (isClosed_le continuous_const c2).inter ((isClosed_le c2 c3).inter
      (isClosed_le c3 (c1.div_const 2)))
  obtain ⟨h0, h1, h2⟩ := hcl
  simp only at h0 h1 h2
  have hUc : ContinuousOn Uf SQ := continuousOn_Uf
  have hVc : ContinuousOn Vf SQ := continuousOn_Vf
  have hLc : ContinuousOn Lf SQ := continuous_Lf.continuousOn
  have hJ := eq_zero_of_mem_closure_on continuousOn_JG SL_subset hxa haSL
    fun a ha => (SL_facts ha).1
  have hI := eq_zero_of_mem_closure_on continuousOn_MIG SL_subset hxa haSL
    fun a ha => (SL_facts ha).2.1
  have hR := eq_zero_of_mem_closure_on continuousOn_MRG SL_subset hxa haSL
    fun a ha => (SL_facts ha).2.2.1
  have hV0 := le_of_mem_closure_on continuousOn_const hVc SL_subset hxa haSL
    fun a ha => (SL_facts ha).2.2.2.2.1.le
  have hUL := le_of_mem_closure_on (F := fun p => Uf p * 0.19) (G := fun p => 24 * Lf p ^ 2)
    (by fun_prop) (by fun_prop) SL_subset hxa haSL fun a ha => (SL_facts ha).2.2.2.2.2.1
  simp only [Uf, Vf, Lf, JG] at hV0 hUL hJ
  have hJ' : fIV θ₂ φ ψ lam (θ₂ - φ) = gI θ₂ lam φ := sub_eq_zero.mp hJ
  rcases h1.lt_or_eq with hφψ | hφψ
  rotate_left
  · subst hφψ
    rcases h2.lt_or_eq with hψ | hψ
    · rcases h0.lt_or_eq with hφ | hφ
      · obtain ⟨e1, e2⟩ := moments_eq_split h0 le_rfl h2 hJ'
        refine hN φ φ lam hφ le_rfl h2 ⟨hJ', ?_⟩
        exact (matching_iff hs (by linarith)
          (continuous_fivePhaseArm le_rfl (by linarith) hJ')).mpr ⟨e1 ▸ hI, e2 ▸ hR⟩
      · subst hφ
        obtain ⟨e1, e2⟩ := moments_eq_split le_rfl le_rfl h2 hJ'
        obtain ⟨hu, -⟩ := gerver_relaxed hπ2.le hθ₁ le_rfl le_rfl hψ hJ' (e1 ▸ hI) (e2 ▸ hR)
        linarith [Uf_edge_nonpos (lam := lam) hθS]
    · subst hψ
      have hL : θ₂ - θ₂ / 2 - θ₂ / 2 = 0 := by ring
      rw [hL] at hUL
      exact corner_contra hθS (by nlinarith) hV0
  · obtain ⟨e1, e2⟩ := moments_eq_split h0 h1 h2 hJ'
    have hM : innerCorner θ₂ (fivePhaseArm θ₂ φ ψ lam) φ =
        tailB θ₂ (fivePhaseArm θ₂ φ ψ lam) (θ₂ - ψ) :=
      (matching_iff hs (by linarith) (continuous_fivePhaseArm h1 (by linarith) hJ')).mpr
        ⟨e1 ▸ hI, e2 ▸ hR⟩
    rcases h0.lt_or_eq with hφ | hφ
    · exact hN φ ψ lam hφ h1 h2 ⟨hJ', hM⟩
    · subst hφ
      rcases h2.lt_or_eq with hψ | hψ
      · obtain ⟨hu, -⟩ := gerver_relaxed hπ2.le hθ₁ le_rfl h1 hψ hJ' (e1 ▸ hI) (e2 ▸ hR)
        linarith [Uf_edge_nonpos (lam := lam) hθS]
      · subst hψ
        have hO' := (gerverTypeMatch_half_iff hs).mp ⟨hJ', hM⟩
        obtain ⟨-, hI', hR'⟩ :=
          (obtuseTypeMatch_iff hπ2.le hπ le_rfl (by linarith) le_rfl (by linarith)).mp hO'
        obtain ⟨hu, -⟩ := obtuse_relaxed hπ2.le hθ₁ le_rfl le_rfl (by linarith) hI' hR'
        linarith [Uf_edge_nonpos (lam := lam) hθS]

end AngledSofa.ObtuseFive
