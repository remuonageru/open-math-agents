import Glue

import Cell1101

namespace QRTrees

open PebbleQuotient OMA.S_oeis_a347637

set_option maxHeartbeats 5000000

set_option maxRecDepth 32000

set_option linter.unusedVariables false

theorem bind1101_0100 : CellHolds 13 0 0 1 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![3,1,0,2],![0,1,2,3],![0,1,3,2]],![![3,0,1,2],![0,1,2,3],![1,0,2,3],![1,0,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 0 1 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 0 1 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 0 1 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_0100 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_0101 : CellHolds 13 1 0 1 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![1,0,2,3],![1,0,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 0 1 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 0 1 0).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 0 1 0).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 0 1 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 0 1 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_0101 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_0110 : CellHolds 13 0 0 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![3,1,0,2],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 0 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 0 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 0 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_0110 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_0111 : CellHolds 13 1 0 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 0 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 0 1 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 0 1 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 0 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 0 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_0111 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_0120 : CellHolds 13 0 0 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![3,1,0,2],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 0 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 0 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 0 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_0120 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_0121 : CellHolds 13 1 0 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 0 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 0 1 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 0 1 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 0 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 0 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_0121 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_0200 : CellHolds 13 0 0 2 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![3,1,0,2],![0,1,2,3],![0,1,3,2]],![![3,0,1,2],![0,1,2,3],![1,0,2,3],![1,0,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 0 2 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 0 2 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 0 2 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_0200 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_0201 : CellHolds 13 1 0 2 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![1,0,2,3],![1,0,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 0 2 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 0 2 0).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 0 2 0).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 0 2 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 0 2 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_0201 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_0210 : CellHolds 13 0 0 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![3,1,0,2],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 0 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 0 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 0 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_0210 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_0211 : CellHolds 13 1 0 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 0 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 0 2 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 0 2 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 0 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 0 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_0211 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_0220 : CellHolds 13 0 0 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![3,1,0,2],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 0 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1=0 := (g.zero_at 1).mpr rfl
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 0 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 0 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_0220 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_0221 : CellHolds 13 1 0 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![1,0,2,3],![1,0,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![1,0,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 0 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 0 2 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 0 2 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 0 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 0 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.zero (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_0221 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1100 : CellHolds 13 0 1 1 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 1 1 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 1 1 0).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 1 1 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 1 1 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_1100 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1101 : CellHolds 13 1 1 1 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 1 1 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 1 1 0).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 1 1 0).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 1 1 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 1 1 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_1101 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1110 : CellHolds 13 0 1 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 1 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 1 1 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 1 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 1 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_1110 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1111 : CellHolds 13 1 1 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 1 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 1 1 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 1 1 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 1 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 1 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_1111 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1120 : CellHolds 13 0 1 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 1 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 1 1 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 1 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 1 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_1120 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1121 : CellHolds 13 1 1 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 1 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 1 1 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 1 1 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 1 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 1 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_1121 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1200 : CellHolds 13 0 1 2 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 1 2 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 1 2 0).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 1 2 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 1 2 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_1200 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1201 : CellHolds 13 1 1 2 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 1 2 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 1 2 0).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 1 2 0).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 1 2 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 1 2 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_1201 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1210 : CellHolds 13 0 1 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 1 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 1 2 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 1 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 1 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_1210 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1211 : CellHolds 13 1 1 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 1 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 1 2 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 1 2 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 1 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 1 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_1211 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1220 : CellHolds 13 0 1 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 1 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 1 2 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 1 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 1 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_1220 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_1221 : CellHolds 13 1 1 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 1 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 1 2 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 1 2 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 1 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 1 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.one (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_1221 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2100 : CellHolds 13 0 2 1 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 2 1 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 2 1 0).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 2 1 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 2 1 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_2100 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2101 : CellHolds 13 1 2 1 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 2 1 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 2 1 0).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 2 1 0).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 2 1 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 2 1 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_2101 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2110 : CellHolds 13 0 2 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 2 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 2 1 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 2 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 2 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_2110 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2111 : CellHolds 13 1 2 1 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 2 1 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 2 1 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 2 1 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 2 1 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 2 1 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_2111 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2120 : CellHolds 13 0 2 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 2 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 2 1 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 2 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 2 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_2120 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2121 : CellHolds 13 1 2 1 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 2 1 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 2 1 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 2 1 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 2 1 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 2 1 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.one (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_2121 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2200 : CellHolds 13 0 2 2 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 2 2 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 2 2 0).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 2 2 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 2 2 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_2200 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2201 : CellHolds 13 1 2 2 0 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,3,2]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 2 2 0) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 2 2 0).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 2 2 0).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 2 2 0).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 2 2 0).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.zero (by decide)
  have ar := row1101_2201 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2210 : CellHolds 13 0 2 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 2 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 2 2 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 2 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 2 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_2210 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2211 : CellHolds 13 1 2 2 1 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 2 2 1) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 2 2 1).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 2 2 1).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 2 2 1).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 2 2 1).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.one (by decide)
  have ar := row1101_2211 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2220 : CellHolds 13 0 2 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![3,0,1,2],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![1,0,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 0 2 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0=0 := (g.zero_at 0).mpr rfl
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 0 2 2 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 0 2 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 0 2 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_2220 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast z0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

theorem bind1101_2221 : CellHolds 13 1 2 2 2 := by
  intro s g k hk odd hb hr can
  let t : Routes := ![![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]],![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3]]]
  have oks : routeOK (repRow 13 1 2 2 2) t := by dsimp only [t]; decide +kernel
  have sem := rawAll_iff g (by omega : 0<k) hb (cap_repState _ _ _ _ _) hr t oks
  refine (threeRow g hr can).trans (Iff.trans ?_ sem)
  change row1101 k (s.r 0) (s.r 1) (s.r 2) (s.r 3) ↔ rawAll k s t
  have q0 : s.q 0=1 := (congrFun g.q 0).trans rfl
  have q1 : s.q 1=1 := (congrFun g.q 1).trans rfl
  have q2 : s.q 2=0 := (congrFun g.q 2).trans rfl
  have q3 : s.q 3=1 := (congrFun g.q 3).trans rfl
  have z0 : s.r 0≠0 := fun e => (by decide : (repRow 13 1 2 2 2).r 0≠0) ((g.zero_at 0).mp e)
  have p0 : 1 ≤ s.r 0 := by omega
  have z1 : s.r 1≠0 := fun e => (by decide : (repRow 13 1 2 2 2).r 1≠0) ((g.zero_at 1).mp e)
  have p1 : 1 ≤ s.r 1 := by omega
  have z2 : s.r 2≠0 := fun e => (by decide : (repRow 13 1 2 2 2).r 2≠0) ((g.zero_at 2).mp e)
  have p2 : 1 ≤ s.r 2 := by omega
  have z3 : s.r 3≠0 := fun e => (by decide : (repRow 13 1 2 2 2).r 3≠0) ((g.zero_at 3).mp e)
  have p3 : 1 ≤ s.r 3 := by omega
  have g0 := g.ab.wide (by decide)
  have g1 := g.bc.wide (by decide)
  have g2 := g.cd.wide (by decide)
  have ar := row1101_2221 (k:ℤ) (s.r 0) (s.r 1) (s.r 2) (s.r 3) (by exact_mod_cast hk) (by exact_mod_cast odd) (Int.natCast_nonneg _) (by exact_mod_cast hb 3) (by exact_mod_cast p0) (by exact_mod_cast g0) (by exact_mod_cast g1) (by exact_mod_cast g2)
  simp [rawAll,exists4,State.legal,rawReply,State.step,t,q0,q1,q2,q3,z0,z1,z2,z3,Nat.cast_sub p0,Nat.cast_sub p1,Nat.cast_sub p2,Nat.cast_sub p3,and_assoc,threeRaw] at ar ⊢
  first | exact ar | exact ar.trans (by tauto)

end QRTrees
