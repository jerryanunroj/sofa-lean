import SofaProof.Obtuse.PatternI.S1959Defs

/-!
# Admissibility gives a triple (Definition 19.4.1)

**Definition 19.4.1** notes that admissibility at the cuts `(φ, χ)` gives
`(K, B_K, D_K) ∈ L_θ(φ, χ)` (Definition 19.2.1). This is `inTriplesI_of_adm`. Only the
contacts of the tail bodies with the cut lines and the floor are used, not the feet.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

variable {θ φ χ : ℝ} {K : Set ℝ²}

theorem convex_le_inner59 (w : ℝ²) (c : ℝ) : Convex ℝ {p : ℝ² | c ≤ ⟪p, w⟫} := by
  intro x hx y hy a b ha hb hab
  have hx' : c ≤ ⟪x, w⟫ := hx
  have hy' : c ≤ ⟪y, w⟫ := hy
  show c ≤ ⟪a • x + b • y, w⟫
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]

theorem isCompact_Bcut_of (hK : IsCompact K) : IsCompact (Bcut θ φ K) :=
  hK.inter_right (isClosed_biInter fun _ _ =>
    isClosed_le continuous_const (continuous_id.inner continuous_const))

theorem convex_Bcut_of (hK : Convex ℝ K) : Convex ℝ (Bcut θ φ K) :=
  hK.inter (convex_iInter₂ fun _ _ => convex_le_inner59 _ _)

theorem isCompact_DcutI_of (hK : IsCompact K) : IsCompact (DcutI χ K) :=
  hK.inter_right (isClosed_biInter fun _ _ =>
    isClosed_le continuous_const (continuous_id.inner continuous_const))

theorem convex_DcutI_of (hK : Convex ℝ K) : Convex ℝ (DcutI χ K) :=
  hK.inter (convex_iInter₂ fun _ _ => convex_le_inner59 _ _)

/-- If every point of a compact nonempty `B` satisfies `c ≤ ⟪p, u ψ⟫`, then
`h_B(ψ + π) ≤ −c`. -/
theorem supportFn_add_pi_le {B : Set ℝ²} (hB : IsCompact B) (hne : B.Nonempty) {ψ c : ℝ}
    (h : ∀ p ∈ B, c ≤ ⟪p, u ψ⟫) : supportFn B (ψ + π) ≤ -c := by
  rw [supportFn_le_iff hB hne]
  intro p hp
  rw [u_add_pi, inner_neg_right]
  linarith [h p hp]

theorem le_supportFn_add_pi {B : Set ℝ²} (hB : IsCompact B) {p : ℝ²} (hp : p ∈ B) (ψ : ℝ) :
    -⟪p, u ψ⟫ ≤ supportFn B (ψ + π) := by
  have := le_supportFn hB hp (ψ + π)
  rwa [u_add_pi, inner_neg_right] at this

/-- **Definition 19.4.1**: a grounded cap that is admissible at `(φ, χ)` (on both sides) gives
`(K, B_K, D_K) ∈ L_θ(φ, χ)`. -/
theorem inTriplesI_of_adm (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K)
    (hg : IsGrounded K) (hφθ : φ ≤ θ) (hχ0 : 0 ≤ χ) (hA : AdmAl θ φ K) (hB : AdmBe θ χ K) :
    InTriplesI θ φ χ K (Bcut θ φ K) (DcutI χ K) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ).ne'
  have hc : 1 + cos θ ≠ 0 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hθπ
    rw [cos_pi] at this; linarith
  have hBc : IsCompact (Bcut θ φ K) := isCompact_Bcut_of hK.isCompact
  have hDc : IsCompact (DcutI χ K) := isCompact_DcutI_of hK.isCompact
  obtain ⟨pB, hpB, hpB0⟩ := hA.floor
  obtain ⟨pD, hpD, hpD0⟩ := hB.floor
  have hBne : (Bcut θ φ K).Nonempty := ⟨pB, hpB⟩
  have hDne : (DcutI χ K).Nonempty := ⟨pD, hpD⟩
  -- the inequalities of the tail bodies
  have wB : ∀ t ∈ Icc φ θ, supportFn K (al θ t) + supportFn (Bcut θ φ K) (al θ t + π) ≤ 1 := by
    intro t ht
    have := supportFn_add_pi_le hBc hBne (ψ := al θ t) (c := supportFn K (al θ t) - 1)
      (fun p hp => by
        have h2 := hp.2
        simp only [mem_iInter] at h2
        exact h2 t ht)
    linarith
  have wD : ∀ t ∈ Icc 0 χ, supportFn K (be t) + supportFn (DcutI χ K) (be t + π) ≤ 1 := by
    intro t ht
    have := supportFn_add_pi_le hDc hDne (ψ := be t) (c := supportFn K (be t) - 1)
      (fun p hp => by
        have h2 := hp.2
        simp only [mem_iInter] at h2
        exact h2 t ht)
    linarith
  refine
    { cap := hK
      grounded := hg
      body_B := ⟨convex_Bcut_of hK.convex, hBc, hBne⟩
      body_D := ⟨convex_DcutI_of hK.convex, hDc, hDne⟩
      B_sub := inter_subset_left
      D_sub := inter_subset_left
      wallB := wB
      wallB_left := ?_
      wallB_right := ?_
      wallD := wD
      wallD_left := ?_
      wallD_right := ?_ }
  · refine le_antisymm (wB φ ⟨le_rfl, hφθ⟩) ?_
    obtain ⟨p, hp, hp0⟩ := hA.wall
    have h1 := le_supportFn_add_pi hBc hp (al θ φ)
    unfold wallAz at hp0
    rw [inner_sub_left, inner_innerC_u_al hs hc] at hp0
    linarith
  · refine le_antisymm (wB θ ⟨hφθ, le_rfl⟩) ?_
    have h1 := le_supportFn_add_pi hBc hpB (al θ θ)
    rw [al_self, inner_u_pi_div_two, hpB0] at h1
    rw [al_self, hK.supp_top]
    linarith
  · refine le_antisymm (wD 0 ⟨le_rfl, hχ0⟩) ?_
    have h1 := le_supportFn_add_pi hDc hpD (be 0)
    rw [be_zero, inner_u_pi_div_two, hpD0] at h1
    rw [be_zero, hK.supp_top]
    linarith
  · refine le_antisymm (wD χ ⟨hχ0, le_rfl⟩) ?_
    obtain ⟨p, hp, hp0⟩ := hB.wall
    have h1 := le_supportFn_add_pi hDc hp (be χ)
    unfold wallBz at hp0
    rw [inner_sub_left, inner_innerC_u_be hs hc] at hp0
    linarith

end AngledSofa.Obtuse.PatternI
