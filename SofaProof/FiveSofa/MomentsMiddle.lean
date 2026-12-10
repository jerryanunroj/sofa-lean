import SofaProof.FiveSofa.MomentsBridge
import SofaProof.ThreeSofa.Arm

/-!
# The middle piece of the obtuse order (Lemma 13.4.2)

On an obtuse-order root the arm on the middle piece `[θ - ψ, ψ]` is
`armMiddle θ h P₂ (t - θ/2)`, with `h = ψ - θ/2` and `P₂ = (f₂ + g₂)/2`. Here
`f₂ = fMid (θ - ψ) = τ + s U` and `g₂ = gII (θ - ψ) = τ + s V`.

Lemma 13.4.2 ("Reflection in the middle phase") says that `F` increases strictly when
`d = |c| - 1/2 < 0` and `0 ≤ U < V ≤ 1`. Section 16.5 uses it for (P1). We prove it from the
closed form: `f' = D S₁ + E C₀`, with `D = (κ₃² P₂ + K₀)/C₀(h) ≤ 0` and
`E = s D/(c - 1/2) ≥ 0`.

* On `[0, h]`, `f'` is decreasing, since `f'' = D C₀ + E κ₃² S₁ ≤ 0`.
* At `h`, the middle equation gives `2 s f'(h) = f₂ + 2 c g₂ + τ - s ≥ s (1 + 2c) > 0`.
* On `[-h, 0]`, `f'(ξ) = f'(-ξ) - 2 D S₁(-ξ) ≥ f'(-ξ)`.

The bounds `U ≥ 0` and `V < 1` come from `MomentSetup` (`X_nonneg`, `V_lt_one`).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set FivePhase ObtuseFive Moments

/-- **The middle arm increases strictly** when `-1/2 < c ≤ 0`, the junction holds,
`τ ≤ f₂` (`U ≥ 0`), `g₂ ≤ τ + s` (`V ≤ 1`) and `f₂ + g₂ ≥ 0` (Lemma 13.4.2). -/
theorem armMiddle_strictMonoOn {θ h f₂ g₂ : ℝ} (hs : 0 < sin θ) (hc0 : cos θ ≤ 0)
    (hc1 : -(1 / 2) < cos θ) (hθ : θ < π) (h0 : 0 ≤ h) (h1 : h ≤ θ / 2)
    (hJ : (f₂ - g₂) * sin θ * C₀ θ h +
      S₁ θ h * ((cos θ + 1 / 2) * (f₂ + g₂) + tan (θ / 2) - sin θ) = 0)
    (hP : 0 ≤ f₂ + g₂) (hU : tan (θ / 2) ≤ f₂) (hV : g₂ ≤ tan (θ / 2) + sin θ) :
    StrictMonoOn (armMiddle θ h ((f₂ + g₂) / 2)) (Icc (-h) h) := by
  set P₂ := (f₂ + g₂) / 2 with hP₂
  have hsne := hs.ne'
  have hcne : cos θ ≠ 1 / 2 := by intro e; linarith
  have hC0 : ∀ ξ ∈ Icc (-h) h, 0 < C₀ θ ξ := fun ξ hξ =>
    C₀_pos hθ (by rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2])
  have hC : 0 < C₀ θ h := hC0 h ⟨by linarith, le_rfl⟩
  obtain ⟨Dc, hDc⟩ : ∃ Dc, Dc = (kappa3Sq θ * P₂ + K₀ θ) / C₀ θ h := ⟨_, rfl⟩
  obtain ⟨pc, hpc⟩ : ∃ pc, pc = (P₂ - K₀ θ * C₂ θ h) / C₀ θ h := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E, E = sin θ * Dc / (cos θ - 1 / 2) := ⟨_, rfl⟩
  have hfun : armMiddle θ h P₂ = fun ξ => pc + Dc * C₂ θ ξ + E * S₁ θ ξ := by
    funext x; rw [armMiddle, hpc, hE', hDc]
  have hder : ∀ ξ, HasDerivAt (armMiddle θ h P₂) (Dc * S₁ θ ξ + E * C₀ θ ξ) ξ := fun ξ => by
    rw [hfun]
    exact (((hasDerivAt_C₂ θ ξ).const_mul Dc).const_add pc).add ((hasDerivAt_S₁ θ ξ).const_mul E)
  -- the signs of `κ₃²`, `K₀`, `D` and `E`
  have hκ : kappa3Sq θ ≤ 0 := by
    rw [kappa3Sq]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith
  have hK : K₀ θ ≤ 0 := by
    rw [K₀]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have : 0 ≤ (1 - cos θ) * (1 / 2 - cos θ) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hD : Dc ≤ 0 := by
    rw [hDc]
    apply div_nonpos_of_nonpos_of_nonneg _ hC.le
    have : 0 ≤ P₂ := by rw [hP₂]; linarith
    nlinarith
  have hE : 0 ≤ E := by
    rw [hE']
    exact div_nonneg_of_nonpos (by nlinarith) (by linarith)
  -- the value at `h`, from the middle equation
  obtain ⟨hl, hr⟩ := armMiddle_of_junction hsne hcne hC.ne' hJ
  have eh := (hder h).unique (hasDerivAt_armMiddle hsne hcne hC.ne' P₂ h)
  rw [hl, hr] at eh
  have hτ := tau_one_add (θ := θ) hsne
  have hph : 0 < Dc * S₁ θ h + E * C₀ θ h := by
    rw [eh]
    have key : (f₂ + cos θ * g₂) / sin θ - (1 + (f₂ - tan (θ / 2)) / sin θ) / 2 =
        (f₂ + 2 * cos θ * g₂ + tan (θ / 2) - sin θ) / (2 * sin θ) := by
      field_simp; ring
    rw [key]
    apply div_pos _ (by positivity)
    have h3 : cos θ * (tan (θ / 2) + sin θ) ≤ cos θ * g₂ := mul_le_mul_of_nonpos_left hV hc0
    have h4 : 0 < sin θ * (1 + 2 * cos θ) := mul_pos hs (by linarith)
    nlinarith
  -- `f'` decreases on `[0, h]`
  set φ' : ℝ → ℝ := fun ξ => Dc * S₁ θ ξ + E * C₀ θ ξ with hφ'
  have hφder : ∀ ξ, HasDerivAt φ' (Dc * C₀ θ ξ + E * (kappa3Sq θ * S₁ θ ξ)) ξ := fun ξ =>
    ((hasDerivAt_S₁ θ ξ).const_mul Dc).add ((hasDerivAt_C₀ θ ξ).const_mul E)
  have hanti : AntitoneOn φ' (Icc 0 h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
    · exact fun ξ _ => (hφder ξ).continuousAt.continuousWithinAt
    · exact fun ξ _ => (hφder ξ).differentiableAt.differentiableWithinAt
    · intro ξ hξ
      rw [interior_Icc] at hξ
      rw [(hφder ξ).deriv]
      have hS : 0 ≤ S₁ θ ξ := ThreeSofa.S₁_nonneg hθ hξ.1.le (by linarith [hξ.2])
      have hCξ : 0 < C₀ θ ξ := hC0 ξ ⟨by linarith [hξ.1], hξ.2.le⟩
      nlinarith [mul_nonneg hE (mul_nonneg (neg_nonneg.mpr hκ) hS),
        mul_nonneg (neg_nonneg.mpr hD) hCξ.le]
  have hpos0 : ∀ ξ ∈ Icc 0 h, 0 < φ' ξ := fun ξ hξ =>
    lt_of_lt_of_le hph (hanti hξ ⟨h0, le_rfl⟩ hξ.2)
  have hpos : ∀ ξ ∈ Icc (-h) h, 0 < φ' ξ := by
    intro ξ hξ
    rcases le_total 0 ξ with hξ0 | hξ0
    · exact hpos0 ξ ⟨hξ0, hξ.2⟩
    · have h5 := hpos0 (-ξ) ⟨by linarith, by linarith [hξ.1]⟩
      have hS : 0 ≤ S₁ θ (-ξ) := ThreeSofa.S₁_nonneg hθ (by linarith) (by linarith [hξ.1])
      have e1 : S₁ θ ξ = -S₁ θ (-ξ) := by rw [S₁_neg, neg_neg]
      have e2 : C₀ θ ξ = C₀ θ (-ξ) := by rw [C₀_neg]
      simp only [hφ'] at h5 ⊢
      rw [e1, e2]
      nlinarith [mul_nonneg (neg_nonneg.mpr hD) hS]
  apply strictMonoOn_of_deriv_pos (convex_Icc (-h) h)
    (continuous_armMiddle θ h P₂).continuousOn
  intro ξ hξ
  rw [interior_Icc] at hξ
  rw [(hder ξ).deriv]
  exact hpos ξ ⟨hξ.1.le, hξ.2.le⟩

/-- **`ObtuseMiddleMono`**: at an obtuse-order root on `[π/2, θ₂)`, `F` increases strictly on
the middle piece `[θ - ψ, ψ]` (Lemma 13.4.2 with `0 ≤ U` and `V < 1`, used in Section 16.5 for
(P1)). -/
theorem obtuseMiddleMono : ObtuseMiddleMono := by
  intro θ hθ φ ψ lam hO
  obtain ⟨hs, hsa, ha0, ha1, hπ, hθ₁⟩ := trig_facts hθ
  obtain ⟨hS, -⟩ := momentSetup_obtuse hθ hO
  obtain ⟨hφ, h1, h2, hM⟩ := hO
  obtain ⟨hJ, -, -⟩ :=
    (obtuseTypeMatch_iff hθ.1 hπ hφ.le (by linarith) h1 (by linarith)).mp hM
  have hL0 : 0 < θ - ψ - φ := by linarith
  have hU := hS.X_nonneg hL0.le
  have hV := hS.V_lt_one
  have hV' := hS.V_gt
  rw [MomentSetup.pw_of_le le_rfl] at hV hV'
  simp only [Xa, Y₁a, show φ + (θ - ψ - φ) = θ - ψ by ring] at hU hV hV'
  rw [le_div_iff₀ hs, zero_mul] at hU
  rw [div_lt_iff₀ hs, one_mul] at hV
  rw [lt_div_iff₀ hs] at hV'
  have hτ : 0 < tan (θ / 2) := by
    have := tau_eq (θ := θ) hs.ne'
    nlinarith
  have hmono := armMiddle_strictMonoOn (f₂ := fMid θ φ lam (θ - ψ)) (g₂ := gII θ φ lam (θ - ψ))
    hs (by linarith) (by linarith) hπ (by linarith) (by linarith) hJ (by nlinarith)
    (by linarith) (by linarith)
  have hC : C₀ θ (ψ - θ / 2) ≠ 0 :=
    (C₀_pos hπ (by rw [abs_le]; constructor <;> linarith)).ne'
  have hl := (armMiddle_of_junction hs.ne' (cos_ne_half_of hθ.1 hπ) hC hJ).1
  have heq : ∀ t ∈ Icc (θ - ψ) ψ, obtuseFivePhaseArm θ φ ψ lam t =
      armMiddle θ (ψ - θ / 2) ((fMid θ φ lam (θ - ψ) + gII θ φ lam (θ - ψ)) / 2)
        (t - θ / 2) := by
    intro t ht
    rw [obtuseFivePhaseArm, if_neg (not_lt.mpr h1)]
    rcases eq_or_lt_of_le ht.1 with e | e
    · rw [← e, obtuseTypeArm_II (by linarith) le_rfl,
        show θ - ψ - θ / 2 = -(ψ - θ / 2) by ring, hl]
    · exact obtuseTypeArm_M (by linarith) e ht.2
  intro x hx y hy hxy
  simp only [Fa]
  rw [heq x hx, heq y hy]
  apply (div_lt_div_iff_of_pos_right hs).mpr
  apply sub_lt_sub_right
  exact hmono ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    (by linarith)

/-- **`FiveBoundsMainAll`** (Lemma 16.1.2 at every root) from the length bound for the Gerver
order alone. -/
theorem fiveBoundsMainAll_of_length (hL : GerverLengthBound) : FiveBoundsMainAll :=
  fiveBoundsMainAll_of hL obtuseMiddleMono

end FiveSofa

end AngledSofa
