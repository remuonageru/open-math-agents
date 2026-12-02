import Glue

import Cell1110

namespace QRTrees

open PebbleQuotient OMA.S_oeis_a347637

set_option maxHeartbeats 5000000

set_option maxRecDepth 32000

set_option linter.unusedVariables false

theorem bind1110_0010 : CellHolds 14 0 0 0 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![2,1,0,3],![1,2,0,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,2,1,3],![1,0,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![2,0,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 0 0 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2=0 := (g.zero_at 2).mpr rfl
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 0 0 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_0010 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_0011 : CellHolds 14 1 0 0 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![2,0,1,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![2,1,0,3],![1,0,2,3]],![![0,2,1,3],![1,2,0,3],![0,1,2,3],![2,0,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 0 0 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 0 0 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 0 0 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 0 0 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 0 0 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_0011 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_0020 : CellHolds 14 0 0 0 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![2,1,0,3],![1,2,0,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,2,1,3],![1,0,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![2,0,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 0 0 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2=0 := (g.zero_at 2).mpr rfl
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 0 0 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_0020 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_0021 : CellHolds 14 1 0 0 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![2,0,1,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![2,1,0,3],![1,0,2,3]],![![0,2,1,3],![1,2,0,3],![0,1,2,3],![2,0,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 0 0 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 0 0 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 0 0 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 0 0 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 0 0 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_0021 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_0110 : CellHolds 14 0 0 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![2,1,0,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 0 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 0 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 0 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_0110 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_0111 : CellHolds 14 1 0 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 0 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 0 1 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 0 1 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 0 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 0 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_0111 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_0120 : CellHolds 14 0 0 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![2,1,0,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 0 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 0 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 0 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_0120 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_0121 : CellHolds 14 1 0 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 0 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 0 1 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 0 1 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 0 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 0 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_0121 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_0210 : CellHolds 14 0 0 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![2,1,0,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 0 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 0 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 0 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_0210 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_0211 : CellHolds 14 1 0 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 0 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 0 2 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 0 2 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 0 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 0 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_0211 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_0220 : CellHolds 14 0 0 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![2,1,0,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 0 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 0 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 0 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_0220 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_0221 : CellHolds 14 1 0 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 0 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 0 2 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 0 2 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 0 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 0 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_0221 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1010 : CellHolds 14 0 1 0 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,2,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 1 0 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 1 0 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 1 0 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 1 0 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_1010 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1011 : CellHolds 14 1 1 0 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![0,2,1,3],![0,1,2,3],![0,1,2,3],![0,2,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 1 0 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 1 0 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 1 0 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 1 0 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 1 0 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_1011 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1020 : CellHolds 14 0 1 0 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,2,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 1 0 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 1 0 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 1 0 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 1 0 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_1020 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1021 : CellHolds 14 1 1 0 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![0,2,1,3],![0,1,2,3],![0,1,2,3],![0,2,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 1 0 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 1 0 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 1 0 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 1 0 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 1 0 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_1021 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1110 : CellHolds 14 0 1 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 1 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 1 1 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 1 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 1 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_1110 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1111 : CellHolds 14 1 1 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 1 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 1 1 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 1 1 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 1 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 1 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_1111 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1120 : CellHolds 14 0 1 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 1 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 1 1 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 1 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 1 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_1120 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1121 : CellHolds 14 1 1 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 1 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 1 1 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 1 1 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 1 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 1 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_1121 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1210 : CellHolds 14 0 1 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 1 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 1 2 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 1 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 1 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_1210 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1211 : CellHolds 14 1 1 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 1 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 1 2 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 1 2 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 1 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 1 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_1211 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1220 : CellHolds 14 0 1 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 1 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 1 2 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 1 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 1 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_1220 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_1221 : CellHolds 14 1 1 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 1 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 1 2 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 1 2 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 1 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 1 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_1221 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2010 : CellHolds 14 0 2 0 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,2,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 2 0 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 2 0 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 2 0 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 2 0 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_2010 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2011 : CellHolds 14 1 2 0 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![0,2,1,3],![0,1,2,3],![0,1,2,3],![0,2,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 2 0 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 2 0 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 2 0 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 2 0 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 2 0 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_2011 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2020 : CellHolds 14 0 2 0 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,2,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 2 0 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 2 0 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 2 0 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 2 0 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_2020 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2021 : CellHolds 14 1 2 0 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,2,1,3],![0,1,2,3]],![![0,2,1,3],![0,1,2,3],![0,1,2,3],![0,2,1,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 2 0 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 2 0 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 2 0 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 2 0 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 2 0 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.zero (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_2021 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2110 : CellHolds 14 0 2 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 2 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 2 1 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 2 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 2 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_2110 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2111 : CellHolds 14 1 2 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 2 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 2 1 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 2 1 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 2 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 2 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_2111 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2120 : CellHolds 14 0 2 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 2 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 2 1 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 2 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 2 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_2120 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2121 : CellHolds 14 1 2 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 2 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 2 1 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 2 1 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 2 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 2 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_2121 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2210 : CellHolds 14 0 2 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 2 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 2 2 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 2 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 2 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_2210 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2211 : CellHolds 14 1 2 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 2 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 2 2 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 2 2 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 2 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 2 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1110_2211 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2220 : CellHolds 14 0 2 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![2,0,1,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 0 2 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 0 2 2 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 0 2 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 0 2 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_2220 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1110_2221 : CellHolds 14 1 2 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 14 1 2 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1110 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=1 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=0 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 14 1 2 2 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 14 1 2 2 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 14 1 2 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 14 1 2 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1110_2221 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

end QRTrees
