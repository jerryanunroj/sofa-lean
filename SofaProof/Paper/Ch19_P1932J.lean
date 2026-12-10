import SofaProof.Paper.Ch19_P1932G4
import SofaProof.Paper.JordanGraph

/-!
# Proposition 19.3.2 (G4): the niche of `K*` above the floor is the interior of a Jordan curve

`Ch19_P1932G4.lean` identifies `N(K*) ∩ {p₂ > 0}` with the region bounded by the tails, the core
and the floor described height by height (`nicheRegion`, `P1335.nicheO`).  Here the region is
identified with the interior of the Jordan curve `Σ ∪ b` formed by the tails, the core and the
floor segment `b = [E_D(0), E_B(θ)]`: the union of the bounded connected components of
`ℝ² \ (Σ ∪ b)` (`P1335.insideOf`, as in Definition 13.3.4).

`proposition_19_3_2_G4_jordan`: for `π/2 < θ ≤ θ_c` and the arm `f` of `G_θ` with datum
`(φ_G, ψ_G)`, `N(K*) ∩ {p₂ > 0} = insideOf (Σ ∪ b)`, this set is a connected component of
`ℝ² \ (Σ ∪ b)` (the only bounded one), and the other component is unbounded.

## Proof

For both families (five-phase and three-phase, `Ch19P1932G4.SweptG`) the left half of `Σ` is the
graph `x = σ_L(y)`, `0 ≤ y ≤ H`, and the right half the mirror graph `x = M - σ_L(y)`
(`Ch19P1932G4.mem_setL`, `mem_setR`); `σ_L` is continuous (the inverse of the strictly monotone
heights of `E_D` and `q`); and `2 σ_L(y) < M` for `0 < y < H`, because the point `(M/2, y)` lies
in the wedge `W(θ/2)` below its apex `q(θ/2) = (M/2, H)`, hence (swept niche) in `N`.  So
`Σ ∪ b = C \ O` for the closed and open regions between the graphs, and
`P1335.insideOf_graph` applies.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19P1932J

open Real Set Bornology AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI
open AngledSofa.FiveSofa (aval bval InCap InWedge Q1 Q2 ED1 ED2 EB1 EB2 Mid Y1 Y2)
open AngledSofa.FiveSofa.SigmaData (σL xD xQ)
open AngledSofa.Obtuse.PatternI.Ch19P1932G4

set_option linter.unusedSectionVars false

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The vertical line through the apex `q(θ/2)` of the middle wedge lies in that wedge below the
apex. -/
theorem inWedge_mid {θ : ℝ} {f : ℝ → ℝ} (h0 : 0 < θ) (hπ : θ < π) {y : ℝ}
    (hy : y < Q2 θ f (θ / 2)) : InWedge θ f (θ / 2) (Q1 θ f (θ / 2)) y := by
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e : tan (θ / 2) * cos (θ / 2) = sin (θ / 2) := by
    rw [tan_eq_sin_div_cos]; field_simp
  have e3 : tan (θ / 2) * cos (θ / 2) - sin (θ / 2) = 0 := by rw [e]; ring
  have hsc := sin_sq_add_cos_sq (θ / 2)
  simp only [FiveSofa.Q2] at hy
  have key : (y - Y2 θ f (θ / 2)) * cos (θ / 2) < -1 := by
    have h2 : y - Y2 θ f (θ / 2) < -(cos (θ / 2) + tan (θ / 2) * sin (θ / 2)) := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 hc
    have e4 : -(cos (θ / 2) + tan (θ / 2) * sin (θ / 2)) * cos (θ / 2) =
        -(cos (θ / 2) ^ 2 + (tan (θ / 2) * cos (θ / 2)) * sin (θ / 2)) := by ring
    rw [e4, e] at h3
    linarith
  simp only [InWedge, aval, bval, FiveSofa.Q1, show θ - θ / 2 = θ / 2 by ring]
  rw [show Y1 θ f (θ / 2) - (tan (θ / 2) * cos (θ / 2) - sin (θ / 2)) - Y1 θ f (θ / 2) = 0 by
    rw [e3]; ring]
  constructor <;> linarith

namespace SweptGJ

variable {θ φ ψ : ℝ} {f : ℝ → ℝ} (W : SweptG θ φ ψ f)
include W

theorem facts : ArmFacts θ f ∧ 0 < ψ ∧ ED1 θ f ψ = Q1 θ f (θ - φ) ∧
    ED2 θ f ψ = Q2 θ f (θ - φ) := by
  obtain ⟨ρ, E, T⟩ := W.tail
  exact ⟨T.dens.arm, T.hψ0, T.join1, T.join2⟩

theorem image_ED2 : ED2 θ f '' Icc 0 ψ = Icc 0 (ED2 θ f ψ) := by
  obtain ⟨A, hψ, -, -⟩ := (facts W)
  refine subset_antisymm (image_subset_iff.2 fun x hx => ED2_mem_le hψ.le W.HG hx) ?_
  intro y hy
  obtain ⟨h1, h2⟩ := xD_spec' A.cont hψ.le hy
  exact ⟨_, h1, h2⟩

theorem image_Q2 : Q2 θ f '' Icc (θ / 2) (θ - φ) = Icc (ED2 θ f ψ) (Q2 θ f (θ / 2)) := by
  obtain ⟨A, -, -, j2⟩ := (facts W)
  refine subset_antisymm (image_subset_iff.2 fun x hx => Q2_mem_le W.hφ W.HG j2 hx) ?_
  intro y hy
  obtain ⟨h1, h2⟩ := xQ_spec' A.cont W.hφ j2 hy
  exact ⟨_, h1, h2⟩

theorem E_mem : 0 < ED2 θ f ψ ∧ ED2 θ f ψ ≤ Q2 θ f (θ / 2) := by
  obtain ⟨A, hψ, -, j2⟩ := (facts W)
  have h := W.HG.1 ⟨le_rfl, hψ.le⟩ ⟨hψ.le, le_rfl⟩ hψ
  rw [FiveSofa.ED2_zero_gen] at h
  exact ⟨h, (ED2_le_H hψ.le W.hφ W.HG j2).2⟩

theorem H_pos : 0 < Q2 θ f (θ / 2) := (E_mem W).1.trans_le (E_mem W).2

/-- `σ_L` is continuous on `[0, H]`. -/
theorem continuousOn_σL : ContinuousOn (σL θ f φ ψ) (Icc 0 (Q2 θ f (θ / 2))) := by
  obtain ⟨A, hψ, j1, j2⟩ := (facts W)
  have hf := A.cont
  have hE := (E_mem W)
  have hD : ContinuousOn (Function.invFunOn (ED2 θ f) (Icc 0 ψ)) (Icc 0 (ED2 θ f ψ)) := by
    have := Acute.continuousOn_invFunOn_image isCompact_Icc
      (FiveSofa.continuous_ED2 (θ := θ) hf).continuousOn W.HG.1.injOn
    rwa [(image_ED2 W)] at this
  have hQ : ContinuousOn (Function.invFunOn (Q2 θ f) (Icc (θ / 2) (θ - φ)))
      (Icc (ED2 θ f ψ) (Q2 θ f (θ / 2))) := by
    have := Acute.continuousOn_invFunOn_image isCompact_Icc
      (FiveSofa.continuous_Q2 (θ := θ) hf).continuousOn W.HG.2.injOn
    rwa [(image_Q2 W)] at this
  have hc1 : ContinuousOn (σL θ f φ ψ) (Icc 0 (ED2 θ f ψ)) := by
    refine ((FiveSofa.continuous_ED1 (θ := θ) hf).comp_continuousOn hD).congr fun y hy => ?_
    simp only [FiveSofa.SigmaData.σL, if_pos hy.2, Function.comp, FiveSofa.SigmaData.xD]
  have hc2 : ContinuousOn (σL θ f φ ψ) (Icc (ED2 θ f ψ) (Q2 θ f (θ / 2))) := by
    refine ((FiveSofa.continuous_Q1 (θ := θ) hf).comp_continuousOn hQ).congr fun y hy => ?_
    simp only [FiveSofa.SigmaData.σL, Function.comp, FiveSofa.SigmaData.xQ,
      FiveSofa.SigmaData.xD]
    split_ifs with h
    · have hy' : y = ED2 θ f ψ := le_antisymm h hy.1
      subst hy'
      have hmD : ED2 θ f ψ ∈ ED2 θ f '' Icc 0 ψ := ⟨ψ, ⟨hψ.le, le_rfl⟩, rfl⟩
      have hmQ : ED2 θ f ψ ∈ Q2 θ f '' Icc (θ / 2) (θ - φ) :=
        ⟨θ - φ, ⟨W.hφ, le_rfl⟩, j2.symm⟩
      have hD1 := Function.invFunOn_mem hmD
      have hD2 := Function.invFunOn_eq hmD
      have hQ1 := Function.invFunOn_mem hmQ
      have hQ2 := Function.invFunOn_eq hmQ
      have e1 : Function.invFunOn (ED2 θ f) (Icc 0 ψ) (ED2 θ f ψ) = ψ :=
        W.HG.1.injOn hD1 ⟨hψ.le, le_rfl⟩ hD2
      have e2 : Function.invFunOn (Q2 θ f) (Icc (θ / 2) (θ - φ)) (ED2 θ f ψ) = θ - φ :=
        W.HG.2.injOn hQ1 ⟨W.hφ, le_rfl⟩ (hQ2.trans j2)
      rw [e1, e2, j1]
    · rfl
  have := hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc hE.1.le hE.2] at this

/-- `2 σ_L(y) < M` for `0 < y < H`: the point `(M/2, y)` lies in the wedge `W(θ/2)`, hence in the
swept niche. -/
theorem two_σL_lt {y : ℝ} (hy : y ∈ Ioo 0 (Q2 θ f (θ / 2))) : 2 * σL θ f φ ψ y < Mid θ f := by
  obtain ⟨A, -, -, -⟩ := (facts W)
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi A.pos A.lt).ne'
  have hw := inWedge_mid (f := f) A.pos A.lt hy.2
  have hp := (W.swept !₂[Q1 θ f (θ / 2), y] (by simpa using hy.1)).1
    ⟨θ / 2, ⟨by linarith [A.pos], by linarith [A.pos]⟩, by simpa using hw⟩
  obtain ⟨-, -, hl, hr⟩ := hp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hl hr
  have := FiveSofa.Q1_sub hs A.cont (θ / 2)
  rw [show θ - θ / 2 = θ / 2 by ring] at this
  linarith

theorem two_σL_le {y : ℝ} (hy : y ∈ Icc 0 (Q2 θ f (θ / 2))) : 2 * σL θ f φ ψ y ≤ Mid θ f := by
  have hcl := (continuousOn_σL W).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_Iic (a := Mid θ f / 2))
  have hsub : Ioo 0 (Q2 θ f (θ / 2)) ⊆ Icc 0 (Q2 θ f (θ / 2)) ∩ σL θ f φ ψ ⁻¹' Iic (Mid θ f / 2) :=
    fun z hz => ⟨Ioo_subset_Icc_self hz, by
      simp only [mem_preimage, mem_Iic]; linarith [(two_σL_lt W) hz]⟩
  have h := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioo (H_pos W).ne] at h
  have := (h hy).2
  simp only [mem_preimage, mem_Iic] at this
  linarith

/-- `Σ` is the union of the graph of `σ_L` over `[0, H]` and its mirror image. -/
theorem mem_sigma_iff (p : E2) :
    p ∈ Ch13.P1335.sigma θ φ ψ f ↔ p 1 ∈ Icc 0 (Q2 θ f (θ / 2)) ∧
      (p 0 = σL θ f φ ψ (p 1) ∨ p 0 = Mid θ f - σL θ f φ ψ (p 1)) := by
  obtain ⟨A, hψ, j1, j2⟩ := (facts W)
  have hf := A.cont
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi A.pos A.lt).ne'
  have hφ := W.hφ
  constructor
  · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · have h := mem_setL hf hψ.le hφ W.HG j1 j2
        (l := FiveSofa.pt (ED1 θ f x) (ED2 θ f x)) (Or.inl ⟨x, hx, rfl⟩)
      exact ⟨h.1, Or.inl h.2⟩
    · rcases le_total (θ / 2) x with h' | h'
      · have h := mem_setL hf hψ.le hφ W.HG j1 j2
          (l := FiveSofa.pt (Q1 θ f x) (Q2 θ f x)) (Or.inr ⟨x, ⟨h', hx.2⟩, rfl⟩)
        exact ⟨h.1, Or.inl h.2⟩
      · have h := mem_setR hs hf hψ.le hφ W.HG j1 j2
          (r := FiveSofa.pt (Q1 θ f x) (Q2 θ f x)) (Or.inr ⟨x, ⟨hx.1, h'⟩, rfl⟩)
        exact ⟨h.1, Or.inr h.2⟩
    · have h := mem_setR hs hf hψ.le hφ W.HG j1 j2
        (r := FiveSofa.pt (EB1 θ f x) (EB2 θ f x)) (Or.inl ⟨x, hx, rfl⟩)
      exact ⟨h.1, Or.inr h.2⟩
  · rintro ⟨hy, h | h⟩ <;> rw [← pt_eta' p, h] <;>
      rcases σL_cases hf hψ.le hφ j2 hy with ⟨x, hx, e1, e2⟩ | ⟨x, hx, e1, e2⟩
    · exact Or.inl (Or.inl ⟨x, hx, by beta_reduce; rw [e1, e2]⟩)
    · exact Or.inl (Or.inr ⟨x, ⟨by linarith [hx.1], hx.2⟩, by beta_reduce; rw [e1, e2]⟩)
    · refine Or.inr ⟨θ - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      have f1 := FiveSofa.ED1_eq (θ := θ) hf x
      have f2 := FiveSofa.ED2_eq (θ := θ) hf x
      beta_reduce
      rw [← f2, e2, show EB1 θ f (θ - x) = Mid θ f - ED1 θ f x by linarith, e1]
    · refine Or.inl (Or.inr ⟨θ - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩)
      have f1 := FiveSofa.Q1_sub hs hf x
      have f2 := FiveSofa.Q2_sub hs hf x
      beta_reduce
      rw [f2, e2, f1, e1]

/-- The base `b = [E_D(0), E_B(θ)]` is the floor segment `[σ_L(0), M - σ_L(0)] × {0}`. -/
theorem mem_base_iff (p : E2) :
    p ∈ Ch13.P1335.base θ f ↔ p 1 = 0 ∧ σL θ f φ ψ 0 ≤ p 0 ∧ p 0 ≤ Mid θ f - σL θ f φ ψ 0 := by
  obtain ⟨A, hψ, -, -⟩ := (facts W)
  have hf := A.cont
  have eD2 : ED2 θ f 0 = 0 := FiveSofa.ED2_zero_gen θ f
  have eB2 : EB2 θ f θ = 0 := by
    have := FiveSofa.ED2_eq (θ := θ) hf 0
    rw [sub_zero] at this; linarith
  have eD1 : ED1 θ f 0 = σL θ f φ ψ 0 := by
    have := σL_ED' hf hψ.le W.HG (x := 0) ⟨le_rfl, hψ.le⟩
    rw [eD2] at this; exact this.symm
  have eB1 : EB1 θ f θ = Mid θ f - σL θ f φ ψ 0 := by
    have := FiveSofa.ED1_eq (θ := θ) hf 0
    rw [sub_zero] at this; linarith
  have hle : σL θ f φ ψ 0 ≤ Mid θ f - σL θ f φ ψ 0 := by
    have := (two_σL_le W) ⟨le_rfl, (H_pos W).le⟩; linarith
  rw [Ch13.P1335.base, eD1, eD2, eB1, eB2]
  constructor
  · intro hz
    obtain ⟨h1, h2, h3⟩ := Ch13.P1335.seg_h hz
    exact ⟨h1, by rwa [min_eq_left hle] at h2, by rwa [max_eq_right hle] at h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact (Ch13.mem_segment_capPt_iff hle p).2 ⟨h1, h2, h3⟩

/-- **`Σ ∪ b` is the boundary curve of the region between the graphs**: `Σ ∪ b = C \ O`. -/
theorem sigma_base_eq :
    Ch13.P1335.sigma θ φ ψ f ∪ Ch13.P1335.base θ f =
      Ch13.P1335.graphC (σL θ f φ ψ) (Q2 θ f (θ / 2)) (Mid θ f) \
        Ch13.P1335.graphO (σL θ f φ ψ) (Q2 θ f (θ / 2)) (Mid θ f) := by
  obtain ⟨A, -, j1, j2⟩ := (facts W)
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi A.pos A.lt).ne'
  have hσH := σL_H hs A.cont (facts W).2.1.le W.hφ W.HG j1 j2
  ext p
  constructor
  · rintro (hp | hp)
    · obtain ⟨hy, h⟩ := ((mem_sigma_iff W) p).1 hp
      have := (two_σL_le W) hy
      refine ⟨⟨hy.1, hy.2, ?_, ?_⟩, fun hO => ?_⟩
      · rcases h with h | h <;> linarith
      · rcases h with h | h <;> linarith
      · obtain ⟨-, -, h1, h2⟩ := hO
        rcases h with h | h <;> linarith
    · obtain ⟨h1, h2, h3⟩ := ((mem_base_iff W) p).1 hp
      refine ⟨⟨h1.ge, h1.le.trans (H_pos W).le, ?_, ?_⟩, fun hO => hO.1.ne' h1⟩ <;> rw [h1] <;>
        assumption
  · rintro ⟨⟨h0, hH, hl, hr⟩, hO⟩
    rcases eq_or_lt_of_le h0 with e | h0'
    · right
      rw [← e] at hl hr
      exact ((mem_base_iff W) p).2 ⟨e.symm, hl, hr⟩
    left
    refine ((mem_sigma_iff W) p).2 ⟨⟨h0, hH⟩, ?_⟩
    rcases eq_or_lt_of_le hH with e | hH'
    · rw [e, hσH] at hl hr ⊢
      left; linarith
    rcases eq_or_lt_of_le hl with e | hl'
    · exact Or.inl e.symm
    rcases eq_or_lt_of_le hr with e | hr'
    · exact Or.inr e
    exact absurd ⟨h0', hH', hl', hr'⟩ hO

/-- **The open niche is the interior of the Jordan curve `Σ ∪ b`.** -/
theorem insideOf_sigma_base :
    (Ch13.P1335.sigma θ φ ψ f ∪ Ch13.P1335.base θ f)ᶜ = Ch13.P1335.nicheO θ φ ψ f ∪
        (Ch13.P1335.graphC (σL θ f φ ψ) (Q2 θ f (θ / 2)) (Mid θ f))ᶜ ∧
      Ch13.P1335.insideOf (Ch13.P1335.sigma θ φ ψ f ∪ Ch13.P1335.base θ f) =
        Ch13.P1335.nicheO θ φ ψ f ∧
      (∀ p ∈ Ch13.P1335.nicheO θ φ ψ f,
        connectedComponentIn (Ch13.P1335.sigma θ φ ψ f ∪ Ch13.P1335.base θ f)ᶜ p =
          Ch13.P1335.nicheO θ φ ψ f) ∧
      (∀ p ∈ (Ch13.P1335.graphC (σL θ f φ ψ) (Q2 θ f (θ / 2)) (Mid θ f))ᶜ,
        connectedComponentIn (Ch13.P1335.sigma θ φ ψ f ∪ Ch13.P1335.base θ f)ᶜ p =
          (Ch13.P1335.graphC (σL θ f φ ψ) (Q2 θ f (θ / 2)) (Mid θ f))ᶜ) ∧
      IsBounded (Ch13.P1335.nicheO θ φ ψ f) ∧
      ¬ IsBounded (Ch13.P1335.graphC (σL θ f φ ψ) (Q2 θ f (θ / 2)) (Mid θ f))ᶜ :=
  Ch13.P1335.insideOf_graph (continuousOn_σL W) (H_pos W) (fun _ hy => (two_σL_lt W) hy)
    (sigma_base_eq W)

end SweptGJ

end AngledSofa.Obtuse.PatternI.Ch19P1932J

namespace AngledSofa.Obtuse.PatternI.Ch19P1932G4

open Real Set Bornology AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI

/-- **Proposition 19.3.2 (G4), the region part, with the region as the interior of a Jordan
curve.**  For `π/2 < θ ≤ θ_c` there is an arm `f` of `G_θ` (`G_θ = sofaOfArm θ f`, datum
`(φ_G, ψ_G)`) such that, with `Σ ∪ b` the closed curve formed by the tails `E_D|_{[0, ψ_G]}`,
`E_B|_{[θ − ψ_G, θ]}`, the core `q|_{I_G}` and the floor segment `b = [E_D(0), E_B(θ)]`:

* `N(K*) ∩ {p₂ > 0} = insideOf (Σ ∪ b)`, the union of the bounded connected components of
  `ℝ² \ (Σ ∪ b)`;
* this set is a connected component of `ℝ² \ (Σ ∪ b)`, the only bounded one: every other point
  of `ℝ² \ (Σ ∪ b)` lies in one unbounded connected component;
* `N(K*) ∩ {p₂ > 0} ⊆ K*`, and it is the height-by-height region `nicheRegion` and
  `P1335.nicheO` (as in `proposition_19_3_2_G4`). -/
theorem proposition_19_3_2_G4_jordan {θ : ℝ} (h0 : π / 2 < θ) (hc : θ ≤ θc) :
    ∃ f : ℝ → ℝ, Gobtuse θ = sofaOfArm θ f ∧
      Ch13.P1335.HeightGraph θ (phiG θ) (psiG θ) f ∧
      nicheI θ (Kstar θ) ∩ {p | 0 < p 1} =
        Ch13.P1335.insideOf (Ch13.P1335.sigma θ (phiG θ) (psiG θ) f ∪ Ch13.P1335.base θ f) ∧
      (∀ p ∈ nicheI θ (Kstar θ) ∩ {p | 0 < p 1},
        connectedComponentIn
          (Ch13.P1335.sigma θ (phiG θ) (psiG θ) f ∪ Ch13.P1335.base θ f)ᶜ p =
          nicheI θ (Kstar θ) ∩ {p | 0 < p 1}) ∧
      IsBounded (nicheI θ (Kstar θ) ∩ {p | 0 < p 1}) ∧
      (∃ U, (Ch13.P1335.sigma θ (phiG θ) (psiG θ) f ∪ Ch13.P1335.base θ f)ᶜ =
          (nicheI θ (Kstar θ) ∩ {p | 0 < p 1}) ∪ U ∧
        (∀ p ∈ U, connectedComponentIn
          (Ch13.P1335.sigma θ (phiG θ) (psiG θ) f ∪ Ch13.P1335.base θ f)ᶜ p = U) ∧
        ¬ IsBounded U) ∧
      nicheI θ (Kstar θ) ∩ {p | 0 < p 1} ⊆ Kstar θ ∧
      nicheI θ (Kstar θ) ∩ {p | 0 < p 1} = nicheRegion θ (Kstar θ) (phiG θ) (psiG θ) ∧
      nicheI θ (Kstar θ) ∩ {p | 0 < p 1} = Ch13.P1335.nicheO θ (phiG θ) (psiG θ) f := by
  obtain ⟨f, W⟩ := sweptG_exists h0 hc
  have hK : Kstar θ = capOf θ (sofaOfArm θ f) := by rw [Kstar, W.hG]
  obtain ⟨hsplit, hin, hcomp, hcomp', hb, hnb⟩ := Ch19P1932J.SweptGJ.insideOf_sigma_base W
  rw [hK, W.niche_eq]
  exact ⟨f, W.hG, W.HG, hin.symm, hcomp, hb, ⟨_, hsplit, hcomp', hnb⟩, W.nicheO_subset,
    W.region_eq'.symm, rfl⟩

end AngledSofa.Obtuse.PatternI.Ch19P1932G4
