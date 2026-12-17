import Pencil

/-! A direct obstruction to equal images over an arbitrary coefficient field. -/
namespace HardSquare.Layer

variable {K : Type} [Field K] {z : K}

theorem core_ne (hz : z ≠ 0) (hp : 1 + z ≠ 0) (n : ℕ) :
    (path z n).core ≠ ⊥ := by
  induction n with
  | zero =>
    change (⊤ : Submodule K (K × K)) ≠ ⊥
    exact top_ne_bot
  | succ n ih =>
    obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp ih
    obtain ⟨v,hv,he⟩ := (path_good hz hp n).reach z hz x hx
    apply (Submodule.ne_bot_iff _).mpr
    refine ⟨v,hv,?_⟩
    intro ev
    have e : v = (0 : Row z n × Row z n) := ev
    rw [e, map_zero] at he
    exact hne he.symm

theorem no_supported_space (hz : z ≠ 0) (hp : 1 + z ≠ 0) (n : ℕ)
    (H : Submodule K (Row z n)) (hd : H ≤ (path z n).op.D)
    (hs : ∀ x ∈ H, ∃ y ∈ H, ((path z n).op.F x, (path z n).op.I x) = pinned z y) :
    H = ⊥ := by
  let T := (path z n).op
  let W := (path z n).core
  have act (x : Row z n) (hx : x ∈ H) :
      T.C x ∈ H ∧ T.M x = 0 ∧ T.L x + z • T.C x = 0 := by
    obtain ⟨y,hy,he⟩ := hs x hx
    have hc : T.C x = y := congrArg (fun p => p.2.1) he
    have hl : T.L x = (-z) • y := congrArg (fun p => p.1.1) he
    exact ⟨hc.symm ▸ hy, congrArg (fun p => p.1.2) he, by rw [hl, hc, neg_smul, neg_add_cancel]⟩
  have st : T.Stable H := by
    intro x hx
    obtain ⟨hc, hm, hl⟩ := act x hx
    exact ⟨(H.add_mem_iff_left (H.smul_mem z hc)).mp (hl.symm ▸ H.zero_mem),
      hm.symm ▸ H.zero_mem, hc⟩
  by_contra hn
  have hg : T.Good z W := path_good hz hp n
  have hw := hg.small H hd hn st
  have zeroL (x) (hx : x ∈ W) : T.L x = 0 := by
    obtain ⟨y, hy, he⟩ := hg.lc _ hx
    exact he.symm.trans (act y (hw hy)).2.2
  have zeroC (x) (hx : x ∈ W) : T.C x = 0 := by
    obtain ⟨y, hy, he⟩ := hg.incl _ hx
    exact he.symm.trans (zeroL _ hy)
  obtain ⟨x,hx,ne⟩ := (Submodule.ne_bot_iff W).mp (core_ne hz hp n)
  obtain ⟨v,hv,hv'⟩ := hg.reach z hz _ hx
  obtain ⟨a,ha,b,hb,rfl⟩ := T.mem_next.mp hv
  change T.L a + T.C b + z • (T.M a + 0) = x at hv'
  rw [zeroL _ ha, zeroC _ hb, (act _ (hw ha)).2.1, add_zero,
      smul_zero, add_zero] at hv'
  exact ne hv'.symm

/-- S A = U A forces A = 0. Forward and backward inclusions are
    stated as pointwise witnesses, with no eigenvalue assumption. -/
theorem equal_images (hz : z ≠ 0) (hp : 1 + z ≠ 0) (n : ℕ)
    (A : Submodule K (Row z n)) (hd : A ≤ (path z n).op.D)
    (fw : ∀ a ∈ A, ∃ b ∈ A, left z n a = pinned z b)
    (bw : ∀ b ∈ A, ∃ a ∈ A, left z n a = pinned z b) :
    A = ⊥ := by
  cases n with
  | zero =>
    have zero_end : ∀ x ∈ A, x.2 = 0 := by
      intro b hb
      obtain ⟨a, _, he⟩ := bw b hb
      exact (congrArg (fun y => y.2.1.2) he).symm
    apply bot_unique
    intro b hb
    obtain ⟨a, ha, he⟩ := bw b hb
    have h₁ : a.1 + z * a.2 = -z * b.1 := congrArg (fun y => y.1.1.1) he
    have h₂ : a.1 = b.1 := congrArg (fun y => y.2.1.1) he
    rw [zero_end a ha, mul_zero, add_zero, h₂, neg_mul] at h₁
    have eq : (1+z) * b.1 = 0 := by
      rw [add_mul, one_mul]
      exact eq_neg_iff_add_eq_zero.mp h₁
    rw [Submodule.mem_bot]
    exact Prod.ext ((mul_eq_zero.mp eq).resolve_left hp) (zero_end b hb)
  | succ n =>
    have lifted : ∀ b ∈ A, ∃ v, pad z n v = b := by
      intro b hb
      obtain ⟨a, _, he⟩ := bw b hb
      exact ⟨(extend z (n+1) (transfer z (n+1) a)).2.1, congrArg (fun y => y.2.1) he⟩
    let H := A.comap (pad z n)
    have hleg : H ≤ (path z n).op.D := fun x hx => pad_legal n x (hd hx)
    have zh : H = ⊥ := by
      apply no_supported_space hz hp n H hleg
      intro x hx
      obtain ⟨b,hb,he⟩ := fw _ hx
      obtain ⟨y,rfl⟩ := lifted _ hb
      refine ⟨y,hb,?_⟩
      change left z (n+1) (pad z n x) = pinned z (pad z n y) at he
      unfold left at he
      rw [shifted, ← pad_pinned] at he
      exact pad_injective z (n+2) he
    apply bot_unique
    intro b hb
    obtain ⟨v,rfl⟩ := lifted _ hb
    have hv : v ∈ H := hb
    rw [zh, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact Submodule.zero_mem _

#print axioms equal_images
end HardSquare.Layer
