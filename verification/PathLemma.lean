import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

open Module

/-!
# Hard-square path operators

This verifies the invariant-space induction used in the proof of PC-90214.
Arrays on all binary paths are stored in nested pairs by last bit.
The submodule D enforces a zero at every illegal word.
The recursion for the three operators is equation (1) of the manuscript.
The base functions and the recursion are over an arbitrary field.
-/

namespace HardSquare

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

structure Layer (K E : Type) [Field K] [AddCommGroup E] [Module K E] where
  L : E →ₗ[K] E
  M : E →ₗ[K] E
  P : E →ₗ[K] E
  D : Submodule K E

namespace Layer

variable (T : Layer K E)

def C := T.L.comp T.P
def F := T.L.prod T.M
def I := (LinearMap.inl K E E).comp T.C
def sigma (t : K) : E × E →ₗ[K] E := LinearMap.fst K E E + t • LinearMap.snd K E E

def up (z : K) : Layer K (E × E) where
  L := T.F.comp (sigma z)
  M := T.I.comp (sigma z)
  P := (LinearMap.inl K E E).comp (LinearMap.fst K E E)
  D := (T.D.comap (LinearMap.fst K E E) ⊓ T.D.comap (LinearMap.snd K E E)) ⊓
    (LinearMap.ker (T.P - LinearMap.id)).comap (LinearMap.snd K E E)

@[simp] theorem sigma_apply (t : K) (x : E × E) : sigma t x = x.1 + t • x.2 := rfl
@[simp] theorem F_apply (x : E) : T.F x = (T.L x, T.M x) := rfl
@[simp] theorem I_apply (x : E) : T.I x = (T.C x, 0) := rfl
theorem up_L (z : K) (x : E × E) : (T.up z).L x = T.F (sigma z x) := rfl
theorem up_M (z : K) (x : E × E) : (T.up z).M x = T.I (sigma z x) := rfl
theorem up_C (z : K) (x : E × E) : (T.up z).C x = T.F x.1 := by
  change T.F (x.1 + z • (0 : E)) = _
  rw [smul_zero, add_zero]

def next (W : Submodule K E) : Submodule K (E × E) := W.map T.F ⊔ W.map T.I

theorem mem_next {W : Submodule K E} {x : E × E} :
    x ∈ T.next W ↔ ∃ a ∈ W, ∃ b ∈ W, T.F a + T.I b = x := by
  constructor
  · intro hx
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩
    exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩

theorem mem_F {W : Submodule K E} {a : E} (ha : a ∈ W) : T.F a ∈ T.next W :=
  Submodule.mem_sup_left (Submodule.mem_map_of_mem ha)

theorem mem_I {W : Submodule K E} {a : E} (ha : a ∈ W) : T.I a ∈ T.next W :=
  Submodule.mem_sup_right (Submodule.mem_map_of_mem ha)

def Stable (Y : Submodule K E) : Prop :=
  ∀ x ∈ Y, T.L x ∈ Y ∧ T.M x ∈ Y ∧ T.C x ∈ Y

/-- Each image assertion is expressed by giving a preimage. -/
structure Good (z : K) (W : Submodule K E) : Prop where
  stable : T.Stable W
  small : ∀ Y : Submodule K E, Y ≤ T.D → Y ≠ ⊥ → T.Stable Y → W ≤ Y
  incl : ∀ x ∈ W, ∃ y ∈ W, T.L y = T.C x
  cl : ∀ x ∈ W, ∃ y ∈ W, T.C (T.L y) = T.C x
  reach : ∀ t : K, t ≠ 0 → ∀ x ∈ W, ∃ u ∈ T.next W, sigma t u = x
  lc : ∀ x ∈ W, ∃ y ∈ W, T.L y + z • T.C y = T.L x
  cm : ∀ x ∈ W, ∃ y ∈ W, T.C (T.L y + z • T.M y) = T.C x

variable {T} {z : K} {W : Submodule K E}

theorem Good.both (h : T.Good z W) {x : E × E} (hx : x ∈ T.next W) :
    x.1 ∈ W ∧ x.2 ∈ W := by
  obtain ⟨a, ha, b, hb, rfl⟩ := T.mem_next.mp hx
  obtain ⟨al, am, _⟩ := h.stable a ha
  exact ⟨W.add_mem al (h.stable b hb).2.2, W.add_mem am (W.zero_mem)⟩

theorem Good.sum (h : T.Good z W) {x : E × E} (hx : x ∈ T.next W) (t : K) :
    sigma t x ∈ W :=
  W.add_mem (h.both hx).1 (W.smul_mem t (h.both hx).2)

theorem Good.first (h : T.Good z W) {x : E × E} (hx : x ∈ T.next W) :
    ∃ a ∈ W, T.L a = x.1 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := T.mem_next.mp hx
  obtain ⟨c, hc, he⟩ := h.incl b hb
  exact ⟨a + c, W.add_mem ha hc, by rw [map_add, he]; rfl⟩

theorem Good.rank [FiniteDimensional K E] (h : T.Good z W) (hz : z ≠ 0) :
    finrank K W ≤ finrank K (T.next W) := by
  have eq : (T.next W).map (sigma z) = W := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact h.sum hx z
    · intro x hx
      exact h.reach z hz x hx
  exact le_trans (le_of_eq (congrArg (fun U : Submodule K E => finrank K U) eq.symm))
    (Submodule.finrank_map_le (sigma z) (T.next W))

/-- The span of the two last-bit slices is stable on the shorter path. -/
theorem descend (hz : z ≠ 0) {Y : Submodule K (E × E)}
    (hd : Y ≤ (T.up z).D) (hn : Y ≠ ⊥) (hs : (T.up z).Stable Y) :
    ∃ B : Submodule K E, B ≤ T.D ∧ B ≠ ⊥ ∧ T.Stable B ∧ ∀ x ∈ B, T.F x ∈ Y := by
  let B := Y.map (LinearMap.fst K E E) ⊔ Y.map (LinearMap.snd K E E)
  have fst {v : E × E} (hv : v ∈ Y) : v.1 ∈ B :=
    Submodule.mem_sup_left ⟨v, hv, rfl⟩
  have snd {v : E × E} (hv : v ∈ Y) : v.2 ∈ B :=
    Submodule.mem_sup_right ⟨v, hv, rfl⟩
  have split {x : E} (hx : x ∈ B) : ∃ u ∈ Y, ∃ v ∈ Y, u.1 + v.2 = x := by
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, e⟩
    exact ⟨u, hu, v, hv, e⟩
  have hfst {v : E × E} (hv : v ∈ Y) : T.F v.1 ∈ Y := by
    rw [← up_C T z]
    exact (hs v hv).2.2
  have hsnd {v : E × E} (hv : v ∈ Y) : T.F v.2 ∈ Y := by
    have e := (hs v hv).1
    rw [up_L, sigma_apply, map_add, map_smul] at e
    exact (Y.smul_mem_iff hz).mp ((Y.add_mem_iff_right (hfst hv)).mp e)
  have hc {v : E × E} (hv : v ∈ Y) : T.C v.2 ∈ B := by
    have h : T.P v.2 - v.2 = 0 := (hd hv).2
    change T.L (T.P v.2) ∈ B
    rw [sub_eq_zero.mp h]
    exact fst (hsnd hv)
  have hit : ∀ x ∈ B, T.F x ∈ Y := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := split hx
    rw [map_add]
    exact Y.add_mem (hfst hu) (hsnd hv)
  refine ⟨B, ?_, ?_, ?_, hit⟩
  · intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := split hx
    exact T.D.add_mem (hd hu).1.1 (hd hv).1.2
  · obtain ⟨v, hv, e⟩ := (Submodule.ne_bot_iff Y).mp hn
    intro hempty
    apply e
    have a := fst hv
    have b := snd hv
    rw [hempty, Submodule.mem_bot] at a b
    exact Prod.ext a b
  · intro x hx
    refine ⟨fst (hit x hx), snd (hit x hx), ?_⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := split hx
    have e : T.C (u.1 + z • u.2) ∈ B := fst (hs u hu).2.1
    rw [map_add, map_smul] at e
    rw [map_add]
    exact B.add_mem ((B.add_mem_iff_left (B.smul_mem z (hc hu))).mp e) (hc hv)

theorem Good.small_up (h : T.Good z W) (hz : z ≠ 0) (Y : Submodule K (E × E))
    (hd : Y ≤ (T.up z).D) (hn : Y ≠ ⊥) (hs : (T.up z).Stable Y) :
    T.next W ≤ Y := by
  obtain ⟨B, db, nb, sb, hit⟩ := descend hz hd hn hs
  have hw := h.small B db nb sb
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := T.mem_next.mp hx
  refine Y.add_mem (hit _ (hw ha)) ?_
  obtain ⟨c, hc, he⟩ := h.cm b hb
  have y : (T.C (T.L c + z • T.M c), (0 : E)) ∈ Y :=
    (hs _ (hit c (hw hc))).2.1
  rw [he] at y
  exact y

theorem Good.reach_up (h : T.Good z W) (hz : z ≠ 0) (t : K) (ht : t ≠ 0)
    (x : E × E) (hx : x ∈ T.next W) :
    ∃ u ∈ (T.up z).next (T.next W), sigma t u = x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := T.mem_next.mp hx
  obtain ⟨w, hw, ew⟩ := h.cl _ (W.sub_mem (W.smul_mem t⁻¹ hb) ha)
  obtain ⟨v, hv, ev⟩ := h.reach z hz _ (W.add_mem ha (h.stable w hw).1)
  have he : T.I (a + T.L w) = t⁻¹ • T.I b := by
    simp only [I_apply, map_add, ew, map_sub, map_smul]
    exact Prod.ext (by simp) (by simp)
  refine ⟨(T.up z).F v + (T.up z).I (-T.F w), ?_, ?_⟩
  · exact ((T.up z).mem_next).mpr ⟨v, hv, _, (T.next W).neg_mem (T.mem_F hw), rfl⟩
  · rw [map_add, sigma_apply, sigma_apply, F_apply, I_apply]
    simp only [smul_zero, add_zero, up_L, up_M, up_C, ev, he,
      smul_inv_smul₀ ht, map_neg]
    change T.F (a + T.L w) + T.I b + -T.F (T.L w) = _
    rw [map_add]
    abel

theorem Good.lc_up (h : T.Good z W) (hz : z ≠ 0) (hp : 1 + z ≠ 0)
    (x : E × E) (hx : x ∈ T.next W) :
    ∃ y ∈ T.next W, (T.up z).L y + z • (T.up z).C y = (T.up z).L x := by
  obtain ⟨v, hv, ev⟩ := h.reach (z / (1 + z)) (div_ne_zero hz hp) _
    (W.smul_mem (1+z)⁻¹ (h.sum hx z))
  refine ⟨v, hv, ?_⟩
  rw [up_L, up_C, up_L, ← map_smul, ← map_add]
  congr 1
  have ee : (1+z) • sigma (z / (1 + z)) v = sigma z x := by
    rw [ev, smul_inv_smul₀ hp]
  rw [sigma_apply, smul_add, smul_smul, mul_div_cancel₀ _ hp] at ee
  rw [← ee, sigma_apply, add_smul, one_smul]
  abel

theorem Good.step (h : T.Good z W) (hz : z ≠ 0) (hp : 1 + z ≠ 0) :
    (T.up z).Good z (T.next W) where
  stable := by
    intro x hx
    rw [up_L, up_M, up_C]
    exact ⟨T.mem_F (h.sum hx z), T.mem_I (h.sum hx z), T.mem_F (h.both hx).1⟩
  small := h.small_up hz
  incl := by
    intro x hx
    obtain ⟨v, hv, ev⟩ := h.reach z hz _ (h.both hx).1
    exact ⟨v, hv, by rw [up_L, up_C, ev]⟩
  cl := by
    intro x hx
    obtain ⟨a, ha, ea⟩ := h.first hx
    obtain ⟨v, hv, ev⟩ := h.reach z hz _ ha
    exact ⟨v, hv, by rw [up_C, up_C, up_L, ev, F_apply T a, ← ea]⟩
  reach := h.reach_up hz
  lc := h.lc_up hz hp
  cm := by
    intro x hx
    obtain ⟨a, ha, ea⟩ := h.first hx
    obtain ⟨b, hb, eb⟩ := h.lc _ ha
    obtain ⟨v, hv, ev⟩ := h.reach z hz _ hb
    refine ⟨v, hv, ?_⟩
    rw [up_C, up_C, up_L, up_M, ev]
    change T.F (T.L b + z • T.C b) = _
    rw [eb, ea]

def one (z : K) : Layer K (K × K) where
  L := (sigma z).prod (sigma z)
  M := (LinearMap.inl K K K).comp (sigma z)
  P := (LinearMap.inl K K K).comp (LinearMap.fst K K K)
  D := ⊤

theorem one_L (v : K × K) :
    (one z).L v = (v.1 + z * v.2, v.1 + z * v.2) := rfl
theorem one_M (v : K × K) :
    (one z).M v = (v.1 + z * v.2, 0) := rfl
theorem one_C (v : K × K) :
    (one z).C v = (v.1, v.1) := by
  change (v.1 + z * 0, v.1 + z * 0) = _
  simp

theorem start (hz : z ≠ 0) (hp : 1 + z ≠ 0) :
    (one z).Good z ⊤ where
  stable := by intro x _; exact ⟨trivial, trivial, trivial⟩
  small := by
    intro Y _ hn hs
    obtain ⟨v, hv, e⟩ := (Submodule.ne_bot_iff Y).mp hn
    obtain ⟨hl, _, hc⟩ := hs v hv
    rw [one_C] at hc
    rw [one_L] at hl
    have dia : ((1,1) : K × K) ∈ Y := by
      by_cases h : v.1 = 0
      · have hb : v.2 ≠ 0 := fun hy => e (Prod.ext h hy)
        apply (Y.smul_mem_iff (mul_ne_zero hz hb)).mp
        simpa [h, Prod.smul_mk] using hl
      · apply (Y.smul_mem_iff h).mp
        simpa [Prod.smul_mk] using hc
    have ax : ((1,0) : K × K) ∈ Y := by
      apply (Y.smul_mem_iff hp).mp
      simpa [one_M, Prod.smul_mk] using (hs _ dia).2.1
    rintro ⟨a,b⟩ _
    have hy := Y.add_mem (Y.smul_mem b dia) (Y.smul_mem (a-b) ax)
    simpa [Prod.smul_mk, Prod.mk_add_mk] using hy
  incl := by
    intro x _
    exact ⟨(x.1,0), trivial, by simp [one_L, one_C]⟩
  cl := by
    intro x _
    exact ⟨(x.1,0), trivial, by simp [one_L, one_C]⟩
  reach := by
    rintro t ht ⟨a,b⟩ _
    let r := (a-b)/t
    refine ⟨(one z).F (r,0) + (one z).I (b-r,0), ?_, ?_⟩
    · exact (mem_next _).mpr ⟨_, trivial, _, trivial, rfl⟩
    · simp [one_L, one_M, one_C, Prod.smul_mk, r, mul_div_cancel₀ _ ht]
  lc := by
    intro x _
    refine ⟨(0,(x.1 + z * x.2)/z), trivial, ?_⟩
    simp [one_L, one_C, Prod.smul_mk, mul_div_cancel₀ _ hz]
  cm := by
    intro x _
    refine ⟨(x.1 / (1+z),0), trivial, ?_⟩
    simp [one_L, one_M, one_C, Prod.smul_mk]
    field_simp

/-- Packaging the ambient spaces lets the type of the arrays grow with the path. -/
structure Path (K : Type) [Field K] where
  E : Type
  [add : AddCommGroup E]
  [mod : Module K E]
  [fin : FiniteDimensional K E]
  op : Layer K E
  core : Submodule K E

attribute [instance] Path.add Path.mod Path.fin

def Path.more (p : Path K) (z : K) : Path K where
  E := p.E × p.E
  op := p.op.up z
  core := p.op.next p.core

/-- The parameter n counts sites after the first one. -/
def path (z : K) : ℕ → Path K
  | 0 => { E := K × K, op := one z, core := ⊤ }
  | n+1 => (path z n).more z

theorem path_good (hz : z ≠ 0) (hp : 1+z ≠ 0) (n : ℕ) :
    (path z n).op.Good z (path z n).core := by
  induction n with
  | zero => exact start hz hp
  | succ n ih => exact ih.step hz hp

theorem monotone_core (hz : z ≠ 0) (hp : 1+z ≠ 0) (n : ℕ) :
    finrank K (path z n).core ≤ finrank K (path z (n+1)).core :=
  (path_good hz hp n).rank hz

/-- Every nonzero common invariant space on a positive-length path
    has dimension at least two. -/
theorem invariant_lower_bound (hz : z ≠ 0) (hp : 1+z ≠ 0) (n : ℕ)
    (S : Submodule K (path z n).E)
    (hd : S ≤ (path z n).op.D) (hs : (path z n).op.Stable S) (hne : S ≠ ⊥) :
    2 ≤ finrank K S := by
  have hm : Monotone (fun k : ℕ => finrank K (path z k).core) :=
    monotone_nat_of_le_succ (monotone_core hz hp)
  have ho : 2 ≤ finrank K (path z 0).core := by
    change 2 ≤ finrank K (⊤ : Submodule K (K × K))
    rw [finrank_top, finrank_prod, finrank_self]
  exact ho.trans ((hm (Nat.zero_le n)).trans
    (Submodule.finrank_mono ((path_good hz hp n).small S hd hne hs)))

theorem no_line (hz : z ≠ 0) (hp : 1+z ≠ 0) (n : ℕ)
    (x : (path z n).E) (hd : x ∈ (path z n).op.D) (l m c : K)
    (hl : (path z n).op.L x = l • x)
    (hm : (path z n).op.M x = m • x)
    (hc : (path z n).op.C x = c • x) : x = 0 := by
  let f := LinearMap.toSpanSingleton K _ x
  let S := LinearMap.range f
  have sub : S ≤ (path z n).op.D := by
    rintro _ ⟨a, rfl⟩
    exact (path z n).op.D.smul_mem a hd
  have st : (path z n).op.Stable S := by
    rintro _ ⟨a, rfl⟩
    have eg : f a = a • x := rfl
    rw [eg, map_smul, map_smul, map_smul, hl, hm, hc, smul_smul, smul_smul, smul_smul]
    exact ⟨⟨a*l,rfl⟩, ⟨a*m,rfl⟩, ⟨a*c,rfl⟩⟩
  have r1 : finrank K S ≤ 1 := by
    have hr := LinearMap.finrank_range_le f
    rw [finrank_self] at hr
    exact hr
  have bot : S = ⊥ := by
    by_contra hn
    exact (by decide : ¬ (2 : ℕ) ≤ 1) ((invariant_lower_bound hz hp n S sub st hn).trans r1)
  have hx : x ∈ S := ⟨1,by simp [f]⟩
  rwa [bot, Submodule.mem_bot] at hx

/-- Two-bit suffixes in nested-pair order 00, 10, 01, 11. -/
def pinned (z : K) (x : E) := (((-z) • x, (0 : E)),(x,(0 : E)))

theorem no_pinned (hz : z ≠ 0) (hp : 1+z ≠ 0) (n : ℕ) (μ : K)
    (x : (path z n).E) (hd : x ∈ (path z n).op.D)
    (he : ((path z n).op.F x, (path z n).op.I x) = μ • pinned z x) : x = 0 := by
  apply no_line hz hp n x hd (μ * (-z)) 0 μ
  · have e := congrArg (fun p => p.1.1) he
    simpa [pinned, Prod.smul_mk, smul_smul] using e
  · have e := congrArg (fun p => p.1.2) he
    simpa [pinned, Prod.smul_mk] using e
  · have e := congrArg (fun p => p.2.1) he
    simpa [pinned, Prod.smul_mk] using e

#print axioms invariant_lower_bound
#print axioms no_pinned

end Layer
end HardSquare
