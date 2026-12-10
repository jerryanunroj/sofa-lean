import SofaProof.Obtuse.PatternI.R2093Local

/-!
# Lemma 20.9.3 (rigidity under horizontal contraction)

We prove `Lem2093` from two inputs:

* the `GobtuseFacts` fields `eq_sdiff` and `regular` (Proposition 20.9.1) and `floor`
  (Proposition 13.3.5), which is used only for nonemptiness;
* the contact data `GContacts θ`, from Proposition 19.3.2 and Lemmas 19.3.3(a), 2.3.4 and
  13.2.4(b).

The proof follows the printed one.

## Main statements

* `eq_of_subset`: the identity case. If `G ⊆ X ∈ S_I`, then `X = G`.
* `translate_subset`: the contraction case. If `G ⊆ Φ(X)`, then `X` contains a horizontal
  translate of `G`.
* `lem2093_of'`: **Lemma 20.9.3** from `eq_sdiff`, `regular`, nonemptiness and the contact
  data.
* `lem2093_of`: **Lemma 20.9.3** (`Lem2093`) from `GobtuseFacts` and `GContacts`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace

namespace R2093

variable {θ : ℝ} {X G : Set ℝ²}

/-! ## The identity case -/

/-- **Proof of Lemma 20.9.3, identity case**: if `G ⊆ X ∈ S_I` and `G = K_G ∖ N(K_G)`, the
contacts of `G` put `X` in the cap `K_G`. So `X` has the same supports on `J` and avoids the
same niche, and `X = G`. -/
theorem eq_of_subset (hθs : 0 < sin θ) (hθ0 : 0 ≤ θ) (hG : G ∈ classI θ) (hne : G.Nonempty)
    (heq : G = capOf θ G \ nicheI θ (capOf θ G)) (hD : ContactData θ G) (hX : X ∈ classI θ)
    (hGX : G ⊆ X) : X = G := by
  have hXne := hne.mono hGX
  have hXcap : X ⊆ capOf θ G := by
    intro r hr
    refine hD.cut r (hX.2.1 hr) ?_ ?_
    · rintro t P Q ⟨ht, hc⟩
      exact hc.bound_id (wedgePair_of_classI hθs.ne' hX hXne (Ioo_subset_Icc_self ht)) hGX r hr
    · rintro t P Q ⟨ht, hc⟩
      exact hc.bound_id (wedgePair_of_classI hθs.ne' hX hXne (Ioo_subset_Icc_self ht)).symm
        hGX r hr
  have hsupp : ∀ ψ ∈ Jθ θ, supportFn X ψ = supportFn G ψ := fun ψ hψ =>
    le_antisymm ((supportFn_mono (isCompact_capOf hθs hθ0 G) hXne hXcap ψ).trans_eq
      (supportFn_capOf hG.1 hne hG.2.1 hθs hθ0 hψ)) (supportFn_mono hX.1 hne hGX ψ)
  have hcapeq : capOf θ X = capOf θ G := by
    unfold capOf
    congr 1
    exact iInter₂_congr fun ψ hψ => by rw [hsupp ψ hψ]
  have h := subset_capOf_sdiff_nicheI hX hXne hθs hθ0
  rw [hcapeq, ← heq] at h
  exact h.antisymm hGX

/-! ## The contraction case -/

/-- Interior points of `G` lie strictly inside the horizontal range of `G`. -/
theorem mem_Ioo_of_mem_interior {A B : ℝ} (hG : projX G ⊆ Icc A B) {p : ℝ²}
    (hp : p ∈ interior G) : A < p 0 ∧ p 0 < B := by
  set f : ℝ → ℝ² := fun s => p + !₂[s, 0] with hf
  have hfc : Continuous f := by
    refine continuous_const.add ?_
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have hf0 : f 0 = p := by
    ext i; fin_cases i <;> simp [hf]
  have hmem : f ⁻¹' interior G ∈ 𝓝 (0 : ℝ) := by
    apply hfc.continuousAt.preimage_mem_nhds
    rw [hf0]; exact isOpen_interior.mem_nhds hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have key : ∀ s, |s| < ε → A ≤ p 0 + s ∧ p 0 + s ≤ B := by
    intro s hs
    have hsb : s ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hs
    have h1 : f s ∈ G := interior_subset (hball hsb)
    have h2 := hG ⟨f s, h1, rfl⟩
    simpa [hf] using h2
  have h1 := key (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  have h2 := key (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  constructor <;> linarith [h1.2, h2.1]

theorem abs_cos_al_lt {t : ℝ} (hθπ : θ < π) (ht : t ∈ Ioo 0 θ) : |cos (θ - t)| < 1 :=
  abs_cos_lt_one_of (by linarith [ht.2]) (by linarith [ht.1])

theorem abs_cos_be_lt {t : ℝ} (hθπ : θ < π) (ht : t ∈ Ioo 0 θ) : |cos (-t)| < 1 := by
  rw [cos_neg]; exact abs_cos_lt_one_of ht.1 (by linarith [ht.2])

/-- **Proof of Lemma 20.9.3, contraction case**: if `G ⊆ Φ(X)` with `X ∈ S_I` and `G` is
regularly closed, then `X` contains a horizontal translate of `G`.

Over the open interval between the abscissae of each contact, the inverse of `φ` is a
translation (`UContact.slope`, `transl_of_slope`). These intervals cover the interior of the
horizontal projection of `G`, so the local translations agree (`exists_const_of_local`).
Lifting the points of `G` over this open projection and taking closures gives the translate. -/
theorem translate_subset (hθs : sin θ ≠ 0) (hθπ : θ < π) (hX : X ∈ classI θ)
    {φ : ℝ → ℝ} (hmono : Monotone φ) (hlip : LipschitzWith 1 φ) (hGX : G ⊆ hcontr φ '' X)
    (hreg : closure (interior G) = G) (hD : ContactData θ G) :
    ∃ c : ℝ, (· + !₂[-c, 0]) '' G ⊆ X := by
  obtain ⟨A, B, hAB, hcov⟩ := hD.cover
  have hloc : ∀ y ∈ Ioo A B, ∃ lo hi c : ℝ, lo < y ∧ y < hi ∧
      ∀ x, lo < φ x → φ x < hi → φ x = x + c := by
    intro y hy
    obtain ⟨t, P, Q, hc, hlo, hhi⟩ := hcov y hy
    have hslope : ∃ a b : ℝ, a ≤ b ∧ φ b - φ a = b - a ∧ φ a = min (P 0) (Q 0) ∧
        φ b = max (P 0) (Q 0) := by
      rcases hc with ⟨ht, hc⟩ | ⟨ht, hc⟩
      · have hXne : X.Nonempty := by
          obtain ⟨r, hr, -⟩ := hGX hc.memP; exact ⟨r, hr⟩
        exact hc.slope hmono hlip hX.1 hX.2.1
          (wedgePair_of_classI hθs hX hXne (Ioo_subset_Icc_self ht)) hGX (abs_cos_al_lt hθπ ht)
      · have hXne : X.Nonempty := by
          obtain ⟨r, hr, -⟩ := hGX hc.memP; exact ⟨r, hr⟩
        exact hc.slope hmono hlip hX.1 hX.2.1
          (wedgePair_of_classI hθs hX hXne (Ioo_subset_Icc_self ht)).symm hGX
          (abs_cos_be_lt hθπ ht)
    obtain ⟨a, b, -, hs, ha, hb⟩ := hslope
    refine ⟨min (P 0) (Q 0), max (P 0) (Q 0), φ a - a, hlo, hhi, fun x h1 h2 => ?_⟩
    rw [← ha] at h1; rw [← hb] at h2
    exact transl_of_slope hmono hlip hs x h1 h2
  obtain ⟨c, hc⟩ := exists_const_of_local hlip.continuous hmono hloc
  refine ⟨c, ?_⟩
  set v : ℝ² := !₂[-c, 0] with hv
  have hint : (· + v) '' interior G ⊆ X := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hA, hB⟩ := mem_Ioo_of_mem_interior hAB hp
    obtain ⟨x, hx, hxp⟩ := hGX (interior_subset hp)
    have h0 : φ (x 0) = p 0 := by rw [← hxp]; simp [hcontr]
    have h1 : x 1 = p 1 := by rw [← hxp]; simp [hcontr]
    have h2 := hc (x 0) (by rw [h0]; exact hA) (by rw [h0]; exact hB)
    have hxe : x = p + v := by
      ext i; fin_cases i
      · simp [hv]; linarith
      · simp [hv, h1]
    show p + v ∈ X
    rw [← hxe]; exact hx
  calc (· + v) '' G = (· + v) '' closure (interior G) := by rw [hreg]
    _ ⊆ closure ((· + v) '' interior G) :=
        image_closure_subset_closure_image (continuous_add_const v)
    _ ⊆ closure X := closure_mono hint
    _ = X := hX.1.isClosed.closure_eq

/-- **Lemma 20.9.3** for a set `G`. Assume `G ∈ S_I` is nonempty, `G = K_G ∖ N(K_G)`, `G` is
regularly closed, and `G` has the contact data. If `Φ(X)` contains a horizontal translate of
`G` for some `X ∈ S_I`, then `X` is a horizontal translate of `G`. -/
theorem rigidity (hθ0 : 0 < θ) (hθπ : θ < π) (hG : G ∈ classI θ) (hne : G.Nonempty)
    (heq : G = capOf θ G \ nicheI θ (capOf θ G)) (hreg : closure (interior G) = G)
    (hD : ContactData θ G) (hX : X ∈ classI θ) {φ : ℝ → ℝ} (hmono : Monotone φ)
    (hlip : LipschitzWith 1 φ) {x₀ : ℝ} (hx₀ : (· + !₂[x₀, 0]) '' G ⊆ hcontr φ '' X) :
    ∃ x : ℝ, X = (· + !₂[x, 0]) '' G := by
  have hθs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  -- absorb the translation into `φ`
  set φ' : ℝ → ℝ := fun y => φ y - x₀ with hφ'
  have hmono' : Monotone φ' := fun a b hab => by simp only [hφ']; linarith [hmono hab]
  have hlip' : LipschitzWith 1 φ' := LipschitzWith.of_dist_le_mul fun a b => by
    have := hlip.dist_le_mul a b
    simp only [hφ', Real.dist_eq, NNReal.coe_one, one_mul] at this ⊢
    rw [show φ a - x₀ - (φ b - x₀) = φ a - φ b by ring]
    exact this
  have hGX : G ⊆ hcontr φ' '' X := by
    intro p hp
    obtain ⟨r, hr, hrp⟩ := hx₀ ⟨p, hp, rfl⟩
    refine ⟨r, hr, ?_⟩
    have h0 : φ (r 0) = p 0 + x₀ := by
      have := congrArg (fun z : ℝ² => z 0) hrp; simpa [hcontr] using this
    have h1 : r 1 = p 1 := by
      have := congrArg (fun z : ℝ² => z 1) hrp; simpa [hcontr] using this
    ext i; fin_cases i
    · simp [hcontr, hφ', h0]
    · simp [hcontr, h1]
  obtain ⟨c, hsub⟩ := translate_subset hθs.ne' hθπ hX hmono' hlip' hGX hreg hD
  set w : ℝ² := !₂[-c, 0] with hw
  set X' := (· + -w) '' X with hX'
  have hX'I : X' ∈ classI θ := by
    refine translate_mem_classI hX (-w) ?_
    rintro _ ⟨p, hp, rfl⟩
    have := hX.2.1 hp
    simpa [Hstrip, hw] using this
  have hGX' : G ⊆ X' := by
    intro p hp
    exact ⟨p + w, hsub ⟨p, hp, rfl⟩, by simp⟩
  have hX'G := eq_of_subset hθs hθ0.le hG hne heq hD hX'I hGX'
  refine ⟨-c, ?_⟩
  rw [← hX'G, hX', image_image]
  have : (fun x : ℝ² => x + -w + !₂[-c, 0]) = id := by funext x; simp [hw]
  rw [this, image_id]

end R2093

/-- **Lemma 20.9.3** (rigidity under horizontal contraction), from:

* the facts `G_θ = K* ∖ N(K*)`, regular closedness (Proposition 20.9.1) and nonemptiness;
* the contact data `GContacts θ` (Proposition 19.3.2, Lemmas 19.3.3(a), 2.3.4, 13.2.4(b)).

Membership `G_θ ∈ S_I` is `gobtuseMem`. -/
theorem lem2093_of' (hne : ∀ θ, π / 2 < θ → θ ≤ θc → (Gobtuse θ).Nonempty)
    (heq : ∀ θ, π / 2 < θ → θ ≤ θc →
      Gobtuse θ = capOf θ (Gobtuse θ) \ nicheI θ (capOf θ (Gobtuse θ)))
    (hreg : ∀ θ, π / 2 < θ → θ ≤ θc → closure (interior (Gobtuse θ)) = Gobtuse θ)
    (hC : ∀ θ, π / 2 < θ → θ ≤ θc → GContacts θ) : Lem2093 := by
  intro θ h0 h1 X hX φ hmono hlip ⟨x₀, hx₀⟩
  have hθπ : θ < π := h1.trans_lt (θc_lt_pi' ThreePhaseMatch.g3StrictAnti)
  exact R2093.rigidity (by linarith [pi_pos]) hθπ (gobtuseMem θ h0 h1) (hne θ h0 h1)
    (heq θ h0 h1) (hreg θ h0 h1) (hC θ h0 h1) hX hmono hlip hx₀

/-- **Lemma 20.9.3** (`Lem2093`) from the assembly input `GobtuseFacts` (Propositions 13.3.5,
19.3.2, 20.9.1) and the contact data `GContacts` of its printed proof. -/
theorem lem2093_of (hF : ∀ θ, π / 2 < θ → θ ≤ θc → GobtuseFacts θ)
    (hC : ∀ θ, π / 2 < θ → θ ≤ θc → GContacts θ) : Lem2093 :=
  lem2093_of'
    (fun θ h0 h1 => by obtain ⟨VL, hVL, -⟩ := (hF θ h0 h1).floor; exact ⟨VL, hVL⟩)
    (fun θ h0 h1 => (hF θ h0 h1).eq_sdiff) (fun θ h0 h1 => (hF θ h0 h1).regular) hC

end AngledSofa.Obtuse.PatternI
