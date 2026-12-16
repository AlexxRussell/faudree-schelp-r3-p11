module

public import R3P11.HostBase

@[expose] public section

namespace P11
open Finset

variable {V : Type} [DecidableEq V]

/-! A row path has distinct rows and a different column witnessing each consecutive
pair. Five rows of degree at least six allow both ends to be padded with new columns. -/
namespace BipRows

private def Jump (N : V → Finset V) (x y u : V) : Prop := u ∈ N x ∧ u ∈ N y

omit [DecidableEq V] in
private theorem Jump.rev {N : V → Finset V} {x y u : V} (h : Jump N x y u) :
    Jump N y x u := ⟨h.2, h.1⟩

private structure Dense (N : V → Finset V) (A B : Finset V) (m : ℕ) : Prop where
  min : 6 ≤ m
  cap : B.card ≤ 2 * m
  sub : ∀ x : V, N x ⊆ B
  large : ∀ x ∈ A, m ≤ (N x).card
  ban : ∀ {a b c d e u v w t : V}, A = {a,b,c,d,e} → ({u,v,w,t} : Finset V).card = 4 →
    Jump N a b u → Jump N b c v → Jump N c d w → Jump N d e t → False

private theorem dense_of_free (c : V → V → Fin 3) (sym : ∀ x y, c x y = c y x)
    (free : Free c) (i : Fin 3) (A B : Finset V) (dj : Disjoint A B) (size : A.card = 5)
    (m : ℕ) (hd : 6 ≤ m) (hb : B.card ≤ 2*m)
    (deg : ∀ a ∈ A, m ≤ (B.filter (fun b => c a b = i)).card) :
    Dense (fun a => B.filter (fun b => c a b = i)) A B m := by
  refine ⟨hd, hb, fun _ => filter_subset _ _, deg, ?_⟩
  intro a b f d e u v w t rows cols hu hv hw ht
  have ha : a ∈ A := by simp [rows]
  have he : e ∈ A := by simp [rows]
  obtain ⟨x, hx, nx⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,v,w,t} : Finset V).card < (B.filter (fun b => c a b = i)).card by
      have := deg a ha
      omega)
  have xcols : ({x,u,v,w,t} : Finset V).card = 5 := by
    rw [card_insert_of_notMem nx, cols]
  obtain ⟨y, hy, ny⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,u,v,w,t} : Finset V).card < (B.filter (fun b => c e b = i)).card by
      have := deg e he
      omega)
  have ycols : ({y,x,u,v,w,t} : Finset V).card = 6 := by
    rw [card_insert_of_notMem ny, xcols]
  have incl : ({y,x,u,v,w,t} : Finset V) ⊆ B := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨(mem_filter.mp hy).1, (mem_filter.mp hx).1, (mem_filter.mp hu.1).1,
      (mem_filter.mp hv.1).1, (mem_filter.mp hw.1).1, (mem_filter.mp ht.1).1⟩
  have nod : [x,a,u,b,v,f,w,d,t,e,y].Nodup := by
    refine (Multiset.toFinset_card_eq_card_iff_nodup
      (m := ([x,a,u,b,v,f,w,d,t,e,y] : Multiset V))).mp ?_
    change ([x,a,u,b,v,f,w,d,t,e,y] : List V).toFinset.card = 11
    have eq : ([x,a,u,b,v,f,w,d,t,e,y] : List V).toFinset = A ∪ {y,x,u,v,w,t} := by
      rw [rows]
      ext r
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, false_or, mem_union,
        mem_insert, mem_singleton, or_comm, or_left_comm]
    rw [eq, card_union_of_disjoint (dj.mono_right incl), size, ycols]
  have long := free i [x,a,u,b,v,f,w,d,t,e,y] nod (by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    rw [sym x a, sym u b, sym v f, sym w d, sym t e]
    exact ⟨(mem_filter.mp hx).2, (mem_filter.mp hu.1).2, (mem_filter.mp hu.2).2,
      (mem_filter.mp hv.1).2, (mem_filter.mp hv.2).2, (mem_filter.mp hw.1).2,
      (mem_filter.mp hw.2).2, (mem_filter.mp ht.1).2, (mem_filter.mp ht.2).2,
      (mem_filter.mp hy).2⟩)
  exact Nat.not_succ_le_self 10 long

variable {N : V → Finset V} {A B : Finset V} {m : ℕ}

/-- After deleting at most three used columns, three pairwise disjoint rows
are possible only at equality. In that case they each contained every deleted
column, and their union covers every remaining column. -/
private theorem Dense.saturated (h : Dense N A B m) {a b e : V} (ha : a ∈ A)
    (hb : b ∈ A) (he : e ∈ A) {D : Finset V} (sub : D ⊆ B) (small : D.card ≤ 3)
    (ab : Disjoint (N a \ D) (N b \ D)) (ae : Disjoint (N a \ D) (N e \ D))
    (be : Disjoint (N b \ D) (N e \ D)) :
    D.card = 3 ∧ D ⊆ N a ∧ D ⊆ N b ∧ D ⊆ N e ∧
      (N a \ D) ∪ (N b \ D) ∪ (N e \ D) = B \ D := by
  have incl : (N a \ D) ∪ (N b \ D) ∪ (N e \ D) ⊆ B \ D :=
    union_subset (union_subset (sdiff_subset_sdiff (h.sub _) le_rfl)
      (sdiff_subset_sdiff (h.sub _) le_rfl)) (sdiff_subset_sdiff (h.sub _) le_rfl)
  have count := card_le_card incl
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ae, be⟩),
    card_union_of_disjoint ab] at count
  have da := h.large _ ha
  have db := h.large _ hb
  have de := h.large _ he
  have ca := le_card_sdiff D (N a)
  have cb := le_card_sdiff D (N b)
  have ce := le_card_sdiff D (N e)
  have cap := h.cap
  have pos := h.min
  have total := card_sdiff_add_card_eq_card sub
  have full : ∀ x ∈ A, (N x \ D).card ≤ m - D.card → D ⊆ N x := by
    intro x hx le
    have eq := card_sdiff_add_card_inter (N x) D
    have dx := h.large _ hx
    have sat : N x ∩ D = D := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact sat ▸ (show N x ∩ D ⊆ N x from inter_subset_left)
  refine ⟨by omega, full _ ha (by omega), full _ hb (by omega), full _ he (by omega),
    eq_of_subset_of_card_le incl ?_⟩
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ae, be⟩),
    card_union_of_disjoint ab]
  omega

local macro "bip_rows " h:ident : tactic =>
  `(tactic| (refine Eq.trans $h ?_; simp only [Finset.insert_eq]; ac_rfl))

local macro "bip_cols " h:ident : tactic =>
  `(tactic| (refine Eq.trans (congrArg Finset.card ?_) $h; simp only [Finset.insert_eq]; ac_rfl))

private theorem Dense.finish (h : Dense N A B m) {a b c d e u v w t : V}
    (hu : Jump N a b u) (hv : Jump N b c v) (hw : Jump N c d w) (ht : Jump N d e t)
    (rows : A = {a,b,c,d,e}) (cols : ({u,v,w,t} : Finset V).card = 4) : False :=
  h.ban rows cols hu hv hw ht

private theorem Dense.add4 (h : Dense N A B m) {a b c d e u v w : V}
    (hu : Jump N a b u) (hv : Jump N b c v) (hw : Jump N c d w)
    (rows : A = {a,b,c,d,e}) (cols : ({u,v,w} : Finset V).card = 3)
    (attach : ∃ r ∈ ({a,b,c,d} : Finset V), ∃ t, Jump N e r t) : False := by
  let D : Finset V := {u,v,w}
  have sub : D ⊆ B := by
    simp only [D, insert_subset_iff, singleton_subset_iff]
    exact ⟨h.sub _ hu.1, h.sub _ hv.1, h.sub _ hw.1⟩
  have fresh : ∀ {t}, t ∉ D → ({t,u,v,w} : Finset V).card = 4 := by
    intro t nt
    rw [card_insert_of_notMem nt, cols]
  by_cases ae : Disjoint (N a \ D) (N e \ D)
  swap
  · obtain ⟨t, ha, he⟩ := not_disjoint_iff.mp ae
    exact h.finish (show Jump N e a t from ⟨(mem_sdiff.mp he).1, (mem_sdiff.mp ha).1⟩)
      hu hv hw (by bip_rows rows) (fresh (mem_sdiff.mp he).2)
  by_cases de : Disjoint (N d \ D) (N e \ D)
  swap
  · obtain ⟨t, hd, he⟩ := not_disjoint_iff.mp de
    have ct := fresh (mem_sdiff.mp he).2
    exact h.finish hu hv hw (show Jump N d e t from ⟨(mem_sdiff.mp hd).1, (mem_sdiff.mp he).1⟩)
      rows (by bip_cols ct)
  by_cases ad : Disjoint (N a \ D) (N d \ D)
  · obtain ⟨_, da, dd, dz, cover⟩ := h.saturated (a := a) (b := d) (e := e)
      (by simp [rows]) (by simp [rows]) (by simp [rows]) sub cols.le ad ae de
    have hb := h.large b (by simp [rows])
    obtain ⟨t, ht, nt⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (N b).card by have := h.min; unfold D; omega)
    have bt : t ∈ B \ D := mem_sdiff.mpr ⟨h.sub _ ht, nt⟩
    rw [← cover, mem_union, mem_union] at bt
    have ct := fresh nt
    have eu : Jump N e d u := ⟨dz (by simp [D]), dd (by simp [D])⟩
    have au : Jump N a d u := ⟨hu.1, dd (by simp [D])⟩
    rcases bt with (ta | td) | te
    · exact h.finish eu hw.rev hv.rev (show Jump N b a t from ⟨ht, (mem_sdiff.mp ta).1⟩)
        (by bip_rows rows) (by bip_cols ct)
    · have ew : Jump N e c w := ⟨dz (by simp [D]), hw.1⟩
      exact h.finish ew hv.rev (show Jump N b d t from ⟨ht, (mem_sdiff.mp td).1⟩)
        au.rev (by bip_rows rows) (by bip_cols ct)
    · have ea : Jump N e a u := ⟨eu.1, hu.1⟩
      have ac : Jump N a c v := ⟨da (by simp [D]), hv.2⟩
      exact h.finish (show Jump N b e t from ⟨ht, (mem_sdiff.mp te).1⟩) ea ac hw
        (by bip_rows rows) ct
  obtain ⟨x, xa, xd⟩ := not_disjoint_iff.mp ad
  have hx : Jump N d a x := ⟨(mem_sdiff.mp xd).1, (mem_sdiff.mp xa).1⟩
  have cx := fresh (mem_sdiff.mp xa).2
  obtain ⟨r, hr, t, ht⟩ := attach
  by_cases nt : t ∈ D
  · simp only [D, mem_insert, mem_singleton] at nt
    rcases nt with rfl | rfl | rfl
    · exact h.finish (show Jump N e b t from ⟨ht.1, hu.2⟩) hv hw hx
        (by bip_rows rows) (by bip_cols cx)
    · exact h.finish (show Jump N e c t from ⟨ht.1, hv.2⟩) hw hx hu
        (by bip_rows rows) (by bip_cols cx)
    · exact h.finish (show Jump N e d t from ⟨ht.1, hw.2⟩) hx hu hv
        (by bip_rows rows) (by bip_cols cx)
  have et := mem_sdiff.mpr (show t ∈ N e ∧ t ∉ D from ⟨ht.1, nt⟩)
  have nx : t ≠ x := by
    intro eq
    subst t
    exact disjoint_left.mp ae xa et
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact disjoint_left.mp ae (mem_sdiff.mpr ⟨ht.2, nt⟩) et
  · have ct : ({t,x,v,w} : Finset V).card = 4 := by
      have nx' := (mem_sdiff.mp xa).2
      simp only [D, mem_insert, mem_singleton, not_or] at nx' nt
      rw [card_insert_of_notMem (by simp [nx, nt]), card_insert_of_notMem (by simp [nx'])]
      have vw : v ≠ w := by
        rintro rfl
        have le := card_insert_le u ({v} : Finset V)
        simp at cols
        simp at le
        omega
      simp [vw]
    exact h.finish ht hv hw hx (by bip_rows rows) (by bip_cols ct)
  · have ct : ({t,x,u,v} : Finset V).card = 4 := by
      have nx' := (mem_sdiff.mp xa).2
      simp only [D, mem_insert, mem_singleton, not_or] at nx' nt
      rw [card_insert_of_notMem (by simp [nx, nt]), card_insert_of_notMem (by simp [nx'])]
      have uv : u ≠ v := by
        rintro rfl
        have le := card_insert_le u ({w} : Finset V)
        simp at cols
        simp at le
        omega
      simp [uv]
    exact h.finish ht hv.rev hu.rev hx.rev (by bip_rows rows) (by bip_cols ct)
  · exact disjoint_left.mp de (mem_sdiff.mpr ⟨ht.2, nt⟩) et

private def Attached (N : V → Finset V) (e : V) (S : Finset V) : Prop :=
  ∃ r ∈ S, ∃ t, Jump N e r t

omit [DecidableEq V] in
private theorem Attached.permute {S T : Finset V} {e : V} (h : Attached N e S) (eq : S = T) :
    Attached N e T := eq ▸ h

private theorem Dense.add3 (h : Dense N A B m) {a b c d e u v : V}
    (hu : Jump N a b u) (hv : Jump N b c v)
    (rows : A = {a,b,c,d,e}) (cols : ({u,v} : Finset V).card = 2)
    (next : Attached N d {a,b,c}) (last : Attached N e {a,b,c,d}) : False := by
  let D : Finset V := {u,v}
  have sub : D ⊆ B := by
    simp only [D, insert_subset_iff, singleton_subset_iff]
    exact ⟨h.sub _ hu.1, h.sub _ hv.1⟩
  have fresh : ∀ {t}, t ∉ D → ({t,u,v} : Finset V).card = 3 := by
    intro t nt
    rw [card_insert_of_notMem nt, cols]
  by_cases ad : Disjoint (N a \ D) (N d \ D)
  swap
  · obtain ⟨t, ha, hd⟩ := not_disjoint_iff.mp ad
    have ht : Jump N d a t := ⟨(mem_sdiff.mp hd).1, (mem_sdiff.mp ha).1⟩
    exact h.add4 ht hu hv (by bip_rows rows) (fresh (mem_sdiff.mp ha).2)
      (last.permute (by simp only [insert_eq]; ac_rfl))
  by_cases cd : Disjoint (N c \ D) (N d \ D)
  swap
  · obtain ⟨t, hc, hd⟩ := not_disjoint_iff.mp cd
    have ht : Jump N c d t := ⟨(mem_sdiff.mp hc).1, (mem_sdiff.mp hd).1⟩
    have ct := fresh (mem_sdiff.mp hd).2
    exact h.add4 hu hv ht rows (by bip_cols ct) last
  by_cases ac : Disjoint (N a \ D) (N c \ D)
  · have bad := (h.saturated (a := a) (b := c) (e := d) (by simp [rows])
      (by simp [rows]) (by simp [rows]) sub (by unfold D; omega) ac ad cd).1
    unfold D at bad
    omega
  obtain ⟨x, xa, xc⟩ := not_disjoint_iff.mp ac
  have hx : Jump N c a x := ⟨(mem_sdiff.mp xc).1, (mem_sdiff.mp xa).1⟩
  have cx := fresh (mem_sdiff.mp xa).2
  obtain ⟨r, hr, t, ht⟩ := next
  by_cases nt : t ∈ D
  · simp only [D, mem_insert, mem_singleton] at nt
    rcases nt with rfl | rfl
    · exact h.add4 (show Jump N d b t from ⟨ht.1, hu.2⟩) hv hx
        (by bip_rows rows) (by bip_cols cx) (last.permute (by simp only [insert_eq]; ac_rfl))
    · exact h.add4 (show Jump N d c t from ⟨ht.1, hv.2⟩) hx hu
        (by bip_rows rows) (by bip_cols cx) (last.permute (by simp only [insert_eq]; ac_rfl))
  have dt := mem_sdiff.mpr (show t ∈ N d ∧ t ∉ D from ⟨ht.1, nt⟩)
  have nx : t ≠ x := by
    intro eq
    subst t
    exact disjoint_left.mp ad xa dt
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact disjoint_left.mp ad (mem_sdiff.mpr ⟨ht.2, nt⟩) dt
  · have ct : ({t,x,v} : Finset V).card = 3 := by
      have nx' := (mem_sdiff.mp xa).2
      simp only [D, mem_insert, mem_singleton, not_or] at nx' nt
      rw [card_insert_of_notMem (by simp [nx, nt]), card_insert_of_notMem (by simp [nx'])]
      simp
    exact h.add4 ht hv hx (by bip_rows rows) (by bip_cols ct)
      (last.permute (by simp only [insert_eq]; ac_rfl))
  · exact disjoint_left.mp cd (mem_sdiff.mpr ⟨ht.2, nt⟩) dt

private theorem Dense.add2 (h : Dense N A B m) {a b c d e u : V}
    (hu : Jump N a b u) (rows : A = {a,b,c,d,e}) (next : Attached N c {a,b})
    (thenD : Attached N d {a,b,c}) (last : Attached N e {a,b,c,d}) : False := by
  let D : Finset V := {u}
  have sub : D ⊆ B := singleton_subset_iff.mpr (h.sub _ hu.1)
  have fresh : ∀ {t}, t ∉ D → ({t,u} : Finset V).card = 2 := by
    intro t nt
    rw [card_insert_of_notMem nt, card_singleton]
  by_cases ac : Disjoint (N a \ D) (N c \ D)
  swap
  · obtain ⟨t, ha, hc⟩ := not_disjoint_iff.mp ac
    have ht : Jump N c a t := ⟨(mem_sdiff.mp hc).1, (mem_sdiff.mp ha).1⟩
    exact h.add3 ht hu (by bip_rows rows) (fresh (mem_sdiff.mp ha).2)
      (thenD.permute (by simp only [insert_eq]; ac_rfl))
      (last.permute (by simp only [insert_eq]; ac_rfl))
  by_cases bc : Disjoint (N b \ D) (N c \ D)
  swap
  · obtain ⟨t, hb, hc⟩ := not_disjoint_iff.mp bc
    have ht : Jump N b c t := ⟨(mem_sdiff.mp hb).1, (mem_sdiff.mp hc).1⟩
    have ct := fresh (mem_sdiff.mp hc).2
    exact h.add3 hu ht rows (by bip_cols ct) thenD last
  by_cases ab : Disjoint (N a \ D) (N b \ D)
  · have bad := (h.saturated (a := a) (b := b) (e := c) (by simp [rows])
      (by simp [rows]) (by simp [rows]) sub (by simp [D]) ab ac bc).1
    simp [D] at bad
  obtain ⟨x, xa, xb⟩ := not_disjoint_iff.mp ab
  have hx : Jump N a b x := ⟨(mem_sdiff.mp xa).1, (mem_sdiff.mp xb).1⟩
  obtain ⟨r, hr, t, ht⟩ := next
  by_cases nt : t ∈ D
  · have eq : t = u := mem_singleton.mp nt
    subst t
    exact h.add3 hx (show Jump N b c u from ⟨hu.2, ht.1⟩) rows
      (fresh (mem_sdiff.mp xa).2) thenD last
  have ct := mem_sdiff.mpr (show t ∈ N c ∧ t ∉ D from ⟨ht.1, nt⟩)
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact disjoint_left.mp ac (mem_sdiff.mpr ⟨ht.2, nt⟩) ct
  · exact disjoint_left.mp bc (mem_sdiff.mpr ⟨ht.2, nt⟩) ct

end BipRows
open BipRows

/-- A row meeting every other row supplies the attachment at each extension. -/
theorem rows_hub (c : V → V → Fin 3) (sym : ∀ x y, c x y = c y x)
    (free : Free c) (i : Fin 3) (A B : Finset V) (dj : Disjoint A B) (size : A.card = 5)
    (d : ℕ) (hd : 6 ≤ d) (hb : B.card ≤ 2*d)
    (deg : ∀ a ∈ A, d ≤ (B.filter (fun b => c a b = i)).card)
    (r : V) (hr : r ∈ A) (hub : ∀ a ∈ A, ¬ Disjoint
      (B.filter (fun b => c a b = i)) (B.filter (fun b => c r b = i))) : False := by
  have h := dense_of_free c sym free i A B dj size d hd hb deg
  have four : (A.erase r).card = 4 := by rw [card_erase_of_mem hr, size]
  obtain ⟨b, f, g, e, _, _, _, _, _, _, rest⟩ := card_eq_four.mp four
  have rows : A = {r,b,f,g,e} := by rw [← rest, insert_erase hr]
  obtain ⟨u, ub, ur⟩ := not_disjoint_iff.mp (hub b (by simp [rows]))
  refine h.add2 (a := r) (b := b) (u := u) ⟨ur, ub⟩ rows ?_ ?_ ?_
  · obtain ⟨t, ht, hr'⟩ := not_disjoint_iff.mp (hub f (by simp [rows]))
    exact ⟨r, by simp, t, ht, hr'⟩
  · obtain ⟨t, ht, hr'⟩ := not_disjoint_iff.mp (hub g (by simp [rows]))
    exact ⟨r, by simp, t, ht, hr'⟩
  · obtain ⟨t, ht, hr'⟩ := not_disjoint_iff.mp (hub e (by simp [rows]))
    exact ⟨r, by simp, t, ht, hr'⟩

theorem rows_disjoint (c : V → V → Fin 3) (sym : ∀ x y, c x y = c y x)
    (free : Free c) (i : Fin 3) (A B : Finset V) (dj : Disjoint A B) (size : A.card = 5)
    (d : ℕ) (hd : 6 ≤ d) (hb : B.card ≤ 2*d)
    (deg : ∀ a ∈ A, d ≤ (B.filter (fun b => c a b = i)).card) :
    ∃ a ∈ A, ∃ b ∈ A, Disjoint (B.filter (fun v => c a v = i))
      (B.filter (fun v => c b v = i)) := by
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < A.card by omega)
  by_contra no
  exact rows_hub c sym free i A B dj size d hd hb deg r hr
    (fun a ha dis => no ⟨a,ha,r,hr,dis⟩)

end P11
