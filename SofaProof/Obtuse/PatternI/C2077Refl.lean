import SofaProof.Obtuse.PatternI.C2076Thm2075
import SofaProof.Obtuse.PatternI.W2092Lim

/-!
# Reflection invariance of the hypotheses of Section 20.7 (`Refl2075`)

The proof of Theorem 20.7.5 ends with "Reflection excludes `β(θ)` as well". We prove the step
`Refl2075` stated in `C2076Thm2075.lean`: the reflection `(x, y) ↦ (−x, y)` carries a maximizing
cap `K` with an unseparated generating set `S` and an approximating sequence as in
Theorem 20.2.3 to a cap `K'` with the same properties, and `|e_{K'}(α(0))| = |e_K(β(θ))|`.

The reflection is `M = mirror (π/2)` of sofa-formal, with `⟪M p, u_ψ⟫ = ⟪p, u_{π − ψ}⟫` and
`h_{M K}(ψ) = h_K(π − ψ)`. The map `ψ ↦ π − ψ` exchanges `α(t)` and `β(θ − t)`, so it preserves
`J = [π/2 − θ, π/2 + θ]` and the polygon normal sets `Θ⋄_n`. Hence `M` carries `W_K(t)` to
`W_{M K}(θ − t)`, the niches `N(K)`, `N_n(K)` to those of `M K`, and the raised polygon
`C⁺_η` at the normal `ψ₀` to the raised polygon of `M K` at `π − ψ₀`.

## Main statements

* `R2077.wedgeS_mirror`: `W_{M A}(t) = M W_A(θ − t)`.
* `R2077.nicheI_mirror`, `R2077.nicheN_mirror`: the niches commute with `M`.
* `R2077.isCapI_mirror`, `R2077.isPolyCapO_mirror`: caps and polygon caps.
* `R2077.unsepMax_reflectX`, `R2077.appSeq2023_reflectX`.
* `refl2075 : Refl2075`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace R2077

/-- The reflection `(x, y) ↦ (−x, y)` as the sofa-formal mirror `M_{π/2}`. -/
local notation "M" => Sofa.mirror (π / 2)

theorem inner_M_u (p : ℝ²) (ψ : ℝ) : ⟪M p, u ψ⟫ = ⟪p, u (π - ψ)⟫ := by
  rw [inner_mirror_u]; congr 2; ring

theorem supportFn_M (A : Set ℝ²) (ψ : ℝ) : supportFn (M '' A) ψ = supportFn A (π - ψ) := by
  rw [supportFn_mirror]; congr 1; ring

theorem M_one (p : ℝ²) : M p 1 = p 1 := by
  simp [mirror_coord_one, show π / 2 + π / 2 = π by ring, sin_pi, cos_pi]

theorem M_zero (p : ℝ²) : M p 0 = -p 0 := by
  simp [mirror_coord_zero, show π / 2 + π / 2 = π by ring, sin_pi, cos_pi]

theorem M_injective : Function.Injective M := (mirror_involutive _).injective

theorem M_Hstrip {p : ℝ²} : M p ∈ Hstrip ↔ p ∈ Hstrip := by
  simp only [Hstrip, mem_ofPred_eq, M_one]

theorem M_image_Hstrip : M '' Hstrip = Hstrip := by
  ext p; rw [mem_mirror_image, M_Hstrip]

/-- The image under `M` of an intersection of half-planes over a set `D` of normals that is
symmetric under `ψ ↦ π − ψ`. -/
theorem M_image_iInter {D : Set ℝ} (hD : ∀ ψ ∈ D, π - ψ ∈ D) (f : ℝ → ℝ) :
    M '' (Hstrip ∩ ⋂ ψ ∈ D, hpLe ψ (f ψ)) = Hstrip ∩ ⋂ ψ ∈ D, hpLe ψ (f (π - ψ)) := by
  ext p
  rw [mem_mirror_image]
  simp only [mem_inter_iff, mem_iInter₂, hpLe, mem_ofPred_eq, M_Hstrip, inner_M_u]
  refine and_congr_right fun _ => ⟨fun h ψ hψ => ?_, fun h ψ hψ => ?_⟩
  · have := h (π - ψ) (hD ψ hψ)
    rwa [sub_sub_cancel] at this
  · have := h (π - ψ) (hD ψ hψ)
    rwa [sub_sub_cancel] at this

theorem Jθ_symm {θ ψ : ℝ} (h : ψ ∈ Jθ θ) : π - ψ ∈ Jθ θ := by
  simp only [Jθ, mem_Icc] at h ⊢; constructor <;> linarith [h.1, h.2]

theorem mesh_symm {θ : ℝ} {n : ℕ} {t : ℝ} (ht : t ∈ meshO θ n) : θ - t ∈ meshO θ n := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨hi0, hin⟩ := Finset.mem_Ioo.1 hi
  have hn' : (0 : ℝ) < n := by exact_mod_cast lt_trans hi0 hin
  refine Finset.mem_image.2 ⟨n - i, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.cast_sub hin.le]
  field_simp

theorem pi_sub_al (θ t : ℝ) : π - al θ t = be (θ - t) := by unfold al be; ring

theorem pi_sub_be (θ t : ℝ) : π - be t = al θ (θ - t) := by unfold al be; ring

theorem diamondO_symm {θ : ℝ} {n : ℕ} {ψ : ℝ} (h : ψ ∈ diamondO θ n) :
    π - ψ ∈ diamondO θ n := by
  rcases h with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | h
  · exact Or.inl (Or.inr ⟨θ - t, mesh_symm ht, (pi_sub_al θ t).symm⟩)
  · exact Or.inl (Or.inl ⟨θ - t, mesh_symm ht, (pi_sub_be θ t).symm⟩)
  · rw [mem_singleton_iff] at h
    right; rw [h, mem_singleton_iff]; ring

/-- `W_{M A}(t) = M W_A(θ − t)`. -/
theorem wedgeS_mirror (θ : ℝ) (A : Set ℝ²) (t : ℝ) :
    wedgeS θ (M '' A) t = M '' wedgeS θ A (θ - t) := by
  ext p
  rw [mem_mirror_image]
  simp only [wedgeS, mem_inter_iff, hpLt, mem_ofPred_eq, supportFn_M, inner_M_u]
  rw [pi_sub_al θ (θ - t), pi_sub_be θ (θ - t), sub_sub_cancel, pi_sub_al θ t, pi_sub_be θ t]
  exact and_comm

theorem nicheI_mirror (θ : ℝ) (A : Set ℝ²) : nicheI θ (M '' A) = M '' nicheI θ A := by
  ext p
  rw [mem_mirror_image]
  simp only [nicheI, mem_iUnion, exists_prop, wedgeS_mirror, mem_mirror_image]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨θ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, h⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨θ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rwa [sub_sub_cancel]

theorem nicheN_mirror (θ : ℝ) (n : ℕ) (A : Set ℝ²) :
    nicheN θ n (M '' A) = M '' nicheN θ n A := by
  ext p
  rw [mem_mirror_image]
  simp only [nicheN, mem_iUnion, exists_prop, wedgeS_mirror, mem_mirror_image]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨θ - t, mesh_symm ht, h⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨θ - t, mesh_symm ht, ?_⟩
    rwa [sub_sub_cancel]

theorem volume_M_diff (A B : Set ℝ²) : volume (M '' A \ M '' B) = volume (A \ B) := by
  rw [← image_sdiff M_injective, volume_mirror_image]

theorem areaI_mirror (θ : ℝ) (A : Set ℝ²) : areaI θ (M '' A) = areaI θ A := by
  rw [areaI, areaI, nicheI_mirror, volume_M_diff]

theorem areaN_mirror (θ : ℝ) (n : ℕ) (A : Set ℝ²) : areaN θ n (M '' A) = areaN θ n A := by
  rw [areaN, areaN, nicheN_mirror, volume_M_diff]

theorem isCapI_mirror {θ : ℝ} {K : Set ℝ²} (hK : IsCapI θ K) : IsCapI θ (M '' K) := by
  refine ⟨convex_mirror_image hK.convex _, isCompact_mirror_image hK.isCompact _,
    hK.nonempty.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact M_Hstrip.2 (hK.subset hp)
  · rw [supportFn_M, show π - π / 2 = π / 2 by ring, hK.supp_top]
  · conv_lhs => rw [hK.eq_iInter]
    rw [M_image_iInter (fun ψ hψ => Jθ_symm hψ)]
    simp only [supportFn_M]

theorem isPolyCapO_mirror {θ : ℝ} {n : ℕ} {K : Set ℝ²} (hK : IsPolyCapO θ n K) :
    IsPolyCapO θ n (M '' K) := by
  refine ⟨isCapI_mirror hK.1, ?_⟩
  conv_lhs => rw [hK.2]
  rw [M_image_iInter (fun ψ hψ => diamondO_symm hψ)]
  simp only [supportFn_M]

/-- The raised polygon of `M K` at the normal `ψ₀` is the image of the raised polygon of `K`
at `π − ψ₀`. -/
theorem raiseO_mirror (θ : ℝ) (n : ℕ) (K : Set ℝ²) (ψ₀ η : ℝ) :
    raiseO θ n (M '' K) ψ₀ η = M '' raiseO θ n K (π - ψ₀) η := by
  unfold raiseO
  rw [M_image_iInter (fun ψ hψ => diamondO_symm hψ)]
  have e : (fun ψ => supportFn (M '' K) ψ + if ψ = ψ₀ then η else 0) =
      fun ψ => supportFn K (π - ψ) + if π - ψ = π - ψ₀ then η else 0 := by
    funext ψ; simp only [supportFn_M, sub_right_inj]
  exact congrArg (fun f : ℝ → ℝ => Hstrip ∩ ⋂ ψ ∈ diamondO θ n, hpLe ψ (f ψ)) e

theorem firstVar204_mirror {θ : ℝ} {n : ℕ} {ε : ℝ} {K : Set ℝ²}
    (hK : FirstVar204 θ n ε K) : FirstVar204 θ n ε (M '' K) := by
  intro t ht ψ₀ hψ₀ ε' hε'
  have hψ₁ : π - ψ₀ ∈ ({al θ (θ - t), be (θ - t)} : Set ℝ) := by
    rcases hψ₀ with rfl | h
    · right; exact pi_sub_al θ t
    · rw [mem_singleton_iff] at h; left; rw [h]; exact pi_sub_be θ t
  filter_upwards [hK (θ - t) (mesh_symm ht) (π - ψ₀) hψ₁ ε' hε'] with η hη
  rwa [raiseO_mirror, areaN_mirror, areaN_mirror]

theorem hausdorffDist_M (A B : Set ℝ²) :
    Metric.hausdorffDist (M '' A) (M '' B) = Metric.hausdorffDist A B := by
  have hiso : Isometry (M) := by
    rw [← coe_mirrorL]; exact (mirrorL (π / 2)).isometry
  exact Metric.hausdorffDist_image hiso

theorem appSeq2023_mirror {θ : ℝ} {K : Set ℝ²} (h : AppSeq2023 θ K) :
    AppSeq2023 θ (M '' K) := by
  obtain ⟨hc, hne, k, Ks, εs, hk, hpoly, hlim, harea, hε0, hvar, hεlim⟩ := h
  refine ⟨isCompact_mirror_image hc _, hne.image _, k, fun i => M '' Ks i, εs, hk,
    fun i => isPolyCapO_mirror (hpoly i), ?_, fun i => ?_, hε0,
    fun i => firstVar204_mirror (hvar i), hεlim⟩
  · simpa only [hausdorffDist_M] using hlim
  · rw [areaN_mirror]; exact harea i

theorem unsepMax_mirror {θ : ℝ} {K S : Set ℝ²} (h : UnsepMax θ K S) :
    UnsepMax θ (M '' K) (M '' S) := by
  obtain ⟨hcap, harea, hc, hne, hsub, hsupp, ⟨a, b, hproj⟩, hns, hnsr⟩ := h
  refine ⟨isCapI_mirror hcap, ?_, isCompact_mirror_image hc _, hne.image _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [areaI_mirror]; exact harea
  · rw [nicheI_mirror, ← image_sdiff M_injective]; exact image_mono hsub
  · intro ψ hψ
    rw [supportFn_M, supportFn_M]; exact hsupp _ (Jθ_symm hψ)
  · refine ⟨-b, -a, ?_⟩
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have : z 0 ∈ Icc a b := hproj ▸ ⟨z, hz, rfl⟩
      show M z 0 ∈ Icc (-b) (-a)
      rw [M_zero]
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · intro hx
      have : -x ∈ projX S := hproj ▸ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      obtain ⟨z, hz, hz0⟩ := this
      refine ⟨M z, ⟨z, hz, rfl⟩, ?_⟩
      show M z 0 = x
      have hz0' : z 0 = -x := hz0
      rw [M_zero, hz0', neg_neg]
  · rw [← reflectX_eq_mirror]; exact hnsr
  · rw [← reflectX_eq_mirror, reflectX_eq_mirror, reflectX_eq_mirror,
      mirror_image_mirror_image]
    exact hns

end R2077

open R2077 in
/-- **Reflection** (end of the proof of Theorem 20.7.5: "Reflection excludes `β(θ)` as well"):
the hypotheses of Section 20.7 are invariant under `(x, y) ↦ (−x, y)`, and the reflection
carries `e_K(β(θ))` to `e_{K'}(α(0))`. -/
theorem refl2075 : Refl2075 := by
  intro θ _ _ K S hU hseq
  simp only [reflectX_eq_mirror]
  refine ⟨unsepMax_mirror hU, appSeq2023_mirror hseq, ?_⟩
  rw [edgeLength_mirror]
  congr 1
  unfold al be
  ring

end AngledSofa.Obtuse.PatternI.C2076
