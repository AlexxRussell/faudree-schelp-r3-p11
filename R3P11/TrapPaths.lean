module

public import R3P11.TrapRows

@[expose] public section

namespace P11.Trap.Frame

variable {V : Type} [DecidableEq V] (F : Frame V)
variable {a b d e : V}

theorem stop (h : F.Q a b d e) {u v w z : V}
    (hu : u ∈ F.B) (hv : v ∈ F.B) (hw : w ∈ F.B) (hz : z ∈ F.B)
    (nn : [F.p,F.q,u,v,w,z].Nodup) (l : List V)
    (pr : l.Perm ([F.x,a,b,d,e] ++ [F.p,F.q,u,v,w,z]))
    (ch : l.IsChain (fun x y => F.c x y = F.i)) : False := by
  obtain ⟨ha,hb,hd,he,hn⟩ := h
  have h₁ : [F.x,a,b,d,e].Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_,hn⟩
    have := F.out
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    grind
  have h₂ : [F.x,a,b,d,e].Disjoint [F.p,F.q,u,v,w,z] := by
    intro r hr hr'
    have hrB : r ∈ F.B := by
      have := F.hp
      have := F.hq
      simp at hr'
      grind
    have hA : r = F.x ∨ r ∈ F.A := by simp at hr; grind
    rcases hA with rfl | hA
    · exact F.outB hrB
    · exact Finset.disjoint_left.mp F.dj hA hrB
  have hlen := F.free F.i l (pr.nodup_iff.mpr (h₁.append nn h₂)) ch
  rw [pr.length_eq] at hlen
  exact absurd hlen (by simp)

theorem swap {r s : V} (h : F.c r s = F.i) : F.c s r = F.i := (F.sym _ _).trans h

theorem tailEdge {u v w : V} (he : e ∈ F.A) :
    ∃ z ∈ F.B, F.c e z = F.i ∧ z ∉ [F.p,F.q,u,v,w] := by
  obtain ⟨z,hz,nz⟩ := takeNew [F.p,F.q,u,v,w] (lt_of_lt_of_le (by simp) (F.high e he))
  exact ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2,nz⟩

theorem endPath (h : F.Q a b d e) (ht : F.T a)
    {u v w : V} (hu : u ∈ F.M a b) (hv : v ∈ F.M b d) (hw : w ∈ F.M d e)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : False := by
  obtain ⟨uB,up,uq,ua,ub⟩ := F.cols hu
  obtain ⟨vB,vp,vq,vb,vd⟩ := F.cols hv
  obtain ⟨wB,wp,wq,wd,we⟩ := F.cols hw
  obtain ⟨z,zB,ez,nz⟩ := F.tailEdge (u := u) (v := v) (w := w) h.2.2.2.1
  have nn : [F.p,F.q,u,v,w,z].Nodup := by
    have := F.pq
    simp at nz ⊢
    grind
  rcases ht with ht | ht
  · apply F.stop h uB vB wB zB nn [F.q,F.x,F.p,a,u,b,v,d,w,e,z]
    · apply List.perm_iff_count.mpr
      intro t
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
      ac_rfl
    · simp only [List.isChain_cons_cons]
      exact ⟨F.swap F.xq,F.xp,F.swap ht,ua,F.swap ub,vb,F.swap vd,wd,F.swap we,ez,.singleton _⟩
  · apply F.stop h uB vB wB zB nn [F.p,F.x,F.q,a,u,b,v,d,w,e,z]
    · apply List.perm_iff_count.mpr
      intro t
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
      ac_rfl
    · simp only [List.isChain_cons_cons]
      exact ⟨F.swap F.xp,F.xq,F.swap ht,ua,F.swap ub,vb,F.swap vd,wd,F.swap we,ez,.singleton _⟩

theorem insidePath (h : F.Q a b d e) {u v : V} (hu : u ∈ F.M d e)
    (hv : v ∈ F.B) (vp : v ≠ F.p) (vq : v ≠ F.q) (uv : u ≠ v)
    (left : (F.D a b ∧ F.c b v = F.i ∧ F.c d v = F.i) ∨
      (F.D b d ∧ F.c a v = F.i ∧ F.c b v = F.i)) : False := by
  obtain ⟨uB,up,uq,ud,ue⟩ := F.cols hu
  obtain ⟨w,hw,nw⟩ := takeNew [F.p,F.q,u,v] (lt_of_lt_of_le (by simp) (F.high a h.1))
  obtain ⟨wB,aw⟩ := Finset.mem_filter.mp hw
  obtain ⟨z,zB,ez,nz⟩ := F.tailEdge (u := u) (v := v) (w := w) h.2.2.2.1
  have nn : [F.p,F.q,u,v,w,z].Nodup := by
    have := F.pq
    simp at nz nw ⊢
    grind
  rcases left with ⟨⟨ap,bq⟩|⟨aq,bp⟩,bv,dv⟩ | ⟨⟨bp,dq⟩|⟨bq,dp⟩,av,bv⟩
  · apply F.stop h uB hv wB zB nn [w,a,F.p,F.x,F.q,b,v,d,u,e,z]
    · apply List.perm_iff_count.mpr
      intro t
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
      ac_rfl
    · simp only [List.isChain_cons_cons]
      exact ⟨F.swap aw,ap,F.swap F.xp,F.xq,F.swap bq,bv,F.swap dv,ud,F.swap ue,ez,.singleton _⟩
  · apply F.stop h uB hv wB zB nn [w,a,F.q,F.x,F.p,b,v,d,u,e,z]
    · apply List.perm_iff_count.mpr
      intro t
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
      ac_rfl
    · simp only [List.isChain_cons_cons]
      exact ⟨F.swap aw,aq,F.swap F.xq,F.xp,F.swap bp,bv,F.swap dv,ud,F.swap ue,ez,.singleton _⟩
  · apply F.stop h uB hv wB zB nn [w,a,v,b,F.p,F.x,F.q,d,u,e,z]
    · apply List.perm_iff_count.mpr
      intro t
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
      ac_rfl
    · simp only [List.isChain_cons_cons]
      exact ⟨F.swap aw,av,F.swap bv,bp,F.swap F.xp,F.xq,F.swap dq,ud,F.swap ue,ez,.singleton _⟩
  · apply F.stop h uB hv wB zB nn [w,a,v,b,F.q,F.x,F.p,d,u,e,z]
    · apply List.perm_iff_count.mpr
      intro t
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
      ac_rfl
    · simp only [List.isChain_cons_cons]
      exact ⟨F.swap aw,av,F.swap bv,bq,F.swap F.xq,F.xp,F.swap dp,ud,F.swap ue,ez,.singleton _⟩

theorem choose {X Y : Finset V} (h : (1 ≤ X.card ∧ 2 ≤ Y.card) ∨ (2 ≤ X.card ∧ 1 ≤ Y.card)) :
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ y := by
  rcases h with ⟨h,g⟩ | ⟨h,g⟩
  · exact two h g
  obtain ⟨y,hy,x,hx,n⟩ := two g h
  exact ⟨x,hx,y,hy,n.symm⟩

theorem join (h : F.Q a b d e) (ht : F.D a b)
    (g : (1 ≤ F.L b d ∧ 2 ≤ F.L d e) ∨ (2 ≤ F.L b d ∧ 1 ≤ F.L d e)) : False := by
  obtain ⟨v,hv,u,hu,n⟩ := choose (X := F.M b d) (Y := F.M d e) g
  obtain ⟨vB,vp,vq,bv,dv⟩ := F.cols hv
  exact F.insidePath h hu vB vp vq n.symm (.inl ⟨ht,bv,dv⟩)

theorem split (h : F.Q a b d e) (ht : F.D b d)
    (g : (1 ≤ F.L a b ∧ 2 ≤ F.L d e) ∨ (2 ≤ F.L a b ∧ 1 ≤ F.L d e)) : False := by
  obtain ⟨v,hv,u,hu,n⟩ := choose (X := F.M a b) (Y := F.M d e) g
  obtain ⟨vB,vp,vq,av,bv⟩ := F.cols hv
  exact F.insidePath h hu vB vp vq n.symm (.inr ⟨ht,av,bv⟩)

end P11.Trap.Frame
