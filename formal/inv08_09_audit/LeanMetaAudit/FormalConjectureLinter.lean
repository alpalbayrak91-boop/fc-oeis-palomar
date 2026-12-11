import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# LeanMetaAudit/FormalConjectureLinter.lean (v1.4)

ProofGate INV-08A..C, yapisal sifirdan-farklilik kapali INV-08E ve INV-09A statik Lean 4 meta-denetcisi.
Kaynak paket: SAAT-alpess758-202612101520 -> KOMUTAN-KURTAR-cd486c9cab -> KOMUTAN-KURTAR-a2791e0a51.

## v1.4 Yukseltmesi
1. Ozyinelemeli `isProvablyNonzeroExpr` (AST): `HMul.hMul a b` (her iki carpan sifirdan farkliysa,
   orn. `2 * n`), `HPow.hPow a k` (taban sifirdan farkliysa, orn. `2 ^ n`, `n ^ 2`),
   `HAdd.hAdd` (`Nat` veya `Nat.cast` uzerinde `n + 1`, `4 * i + 1` gibi kesin pozitif toplamlar),
   `Real.exp` / `Complex.exp` / `Nat.centralBinom` / `Nat.factorial` uzerindeki yanlis-pozitif
   INV-08E uyarilarini temizler.
2. `GE.ge` (`lhs ≥ 1`) koruma cikariminda `rhs` yerine `lhs` donduren duzeltme (`-DwarningAsError=true`
   altinda yakalanan semantik hata giderildi), `INV-08B` yuzey `n - 1` (`@HSub.hSub Nat ...` /
   `@Sub.sub Nat ...` / `Nat.sub`) AST tespiti (`GE.ge`/`GT.gt` korumalari dahil), `PNat` / `Fin n`
   baglayici korumalari ve `Fact (Nat.Prime p)` / `Nat.Composite` tip-sinifi korumalari eklendi.
3. Dosya sonuna 5 adet `sorry` icermeyen derleme-zamani (`#eval`) AST regresyon testi eklendi.
-/

open Lean Elab Command Meta

namespace LeanMetaAudit

structure AuditFinding where
  ruleId : String
  severity : String
  message : String
  deriving Repr, BEq

private def collectTypeConsts (e : Expr) : NameSet :=
  e.foldConsts {} (fun n acc => acc.insert n)

private def hasAny (ns : NameSet) (candidates : List Name) : Bool :=
  candidates.any ns.contains

private partial def hasNatSubExpr (e : Expr) : Bool :=
  let e := e.consumeMData
  let here : Bool :=
    e.isAppOfArity ``Nat.sub 2 ||
    (e.isAppOfArity ``HSub.hSub 6 && (e.getArg! 0).consumeMData.isConstOf ``Nat) ||
    (e.isAppOfArity ``Sub.sub 4 && (e.getArg! 0).consumeMData.isConstOf ``Nat)
  if here then true
  else match e with
  | .app f a => hasNatSubExpr f || hasNatSubExpr a
  | .lam _ t b _ => hasNatSubExpr t || hasNatSubExpr b
  | .forallE _ t b _ => hasNatSubExpr t || hasNatSubExpr b
  | .letE _ t v b _ => hasNatSubExpr t || hasNatSubExpr v || hasNatSubExpr b
  | _ => false

private partial def stripCasts (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isApp then
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConst then
      let n := fn.constName!
      if n == `Nat.cast || n == `Int.cast || n == `Int.ofNat || n == `Rat.ofInt ||
         n == `Rat.cast || n == `Subtype.val then
        if _h : 0 < args.size then stripCasts args[args.size - 1]! else e
      else e
    else e
  else e

private partial def natLitVal? (e : Expr) : Option Nat :=
  let e := stripCasts e
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isConstOf ``Nat.zero || e.isConstOf `Zero.zero then some 0
    else if e.isConstOf `One.one then some 1
    else if e.isAppOfArity ``OfNat.ofNat 3 then
      natLitVal? (e.getArg! 1)
    else if e.isAppOfArity ``Nat.succ 1 then
      (natLitVal? (e.getArg! 0)).map (· + 1)
    else none

private def isZeroExpr (e : Expr) : Bool :=
  natLitVal? e == some 0

private def isPosNatLit (e : Expr) : Bool :=
  match natLitVal? e with
  | some n => n > 0
  | none => false

private partial def extractNonzeroGuards (h : Expr) : Array Expr :=
  let h := h.consumeMData
  if h.isAppOfArity ``And 2 then
    extractNonzeroGuards (h.getArg! 0) ++ extractNonzeroGuards (h.getArg! 1)
  else if h.isAppOfArity ``Ne 3 then
    let lhs := h.getArg! 1
    let rhs := h.getArg! 2
    if isZeroExpr rhs then #[stripCasts lhs]
    else if isZeroExpr lhs then #[stripCasts rhs]
    else #[]
  else if h.isAppOfArity ``Not 1 then
    let inner := (h.getArg! 0).consumeMData
    if inner.isAppOfArity ``Eq 3 then
      let lhs := inner.getArg! 1
      let rhs := inner.getArg! 2
      if isZeroExpr rhs then #[stripCasts lhs]
      else if isZeroExpr lhs then #[stripCasts rhs]
      else #[]
    else #[]
  else if h.isAppOfArity ``LT.lt 4 then
    let lhs := h.getArg! 2
    let rhs := h.getArg! 3
    if isZeroExpr lhs || isPosNatLit lhs then #[stripCasts rhs] else #[]
  else if h.isAppOfArity ``Nat.lt 2 then
    let lhs := h.getArg! 0
    let rhs := h.getArg! 1
    if isZeroExpr lhs || isPosNatLit lhs then #[stripCasts rhs] else #[]
  else if h.isAppOfArity ``GT.gt 4 then
    let lhs := h.getArg! 2
    let rhs := h.getArg! 3
    if isZeroExpr rhs || isPosNatLit rhs then #[stripCasts lhs] else #[]
  else if h.isAppOfArity ``LE.le 4 then
    let lhs := h.getArg! 2
    let rhs := h.getArg! 3
    if isPosNatLit lhs then #[stripCasts rhs] else #[]
  else if h.isAppOfArity ``Nat.le 2 then
    let lhs := h.getArg! 0
    let rhs := h.getArg! 1
    if isPosNatLit lhs then #[stripCasts rhs] else #[]
  else if h.isAppOfArity ``GE.ge 4 then
    let lhs := h.getArg! 2
    let rhs := h.getArg! 3
    if isPosNatLit rhs then #[stripCasts lhs] else #[]
  else if h.isApp then
    let fn := h.getAppFn
    let args := h.getAppArgs
    if fn.isConst then
      let n := fn.constName!
      if n == `NeZero || n == `Pos || n == `IsUnit || n == `Nat.Prime || n == `Nat.Composite then
        if _hsz : 0 < args.size then #[stripCasts args[args.size - 1]!] else #[]
      else if n == `Fact && args.size == 1 then
        extractNonzeroGuards args[0]!
      else #[]
    else #[]
  else #[]

private partial def isNatNonnegExpr (e : Expr) (natFVars : Array FVarId) : Bool :=
  let es := stripCasts e
  match natLitVal? es with
  | some _ => true
  | none =>
    if es.isFVar && natFVars.contains es.fvarId! then true
    else if es.isAppOfArity ``Nat.succ 1 then isNatNonnegExpr (es.getArg! 0) natFVars
    else if es.isAppOfArity ``HAdd.hAdd 6 then
      isNatNonnegExpr (es.getArg! 4) natFVars && isNatNonnegExpr (es.getArg! 5) natFVars
    else if es.isAppOfArity ``HMul.hMul 6 then
      isNatNonnegExpr (es.getArg! 4) natFVars && isNatNonnegExpr (es.getArg! 5) natFVars
    else if es.isAppOfArity ``HPow.hPow 6 then
      isNatNonnegExpr (es.getArg! 4) natFVars && isNatNonnegExpr (es.getArg! 5) natFVars
    else false

private partial def isProvablyNonzeroExpr (e : Expr) (guards : Array Expr) (natFVars : Array FVarId) : Bool :=
  if isPosNatLit e then true
  else
    let es := stripCasts e
    if isPosNatLit es then true
    else if es.isConstOf `Real.pi then true
    else if guards.any (fun g => g == es) then true
    else if es.isAppOfArity ``Nat.succ 1 && isNatNonnegExpr (es.getArg! 0) natFVars then true
    else if es.isAppOfArity ``HMul.hMul 6 then
      isProvablyNonzeroExpr (es.getArg! 4) guards natFVars &&
      isProvablyNonzeroExpr (es.getArg! 5) guards natFVars
    else if es.isAppOfArity ``HPow.hPow 6 then
      isProvablyNonzeroExpr (es.getArg! 4) guards natFVars
    else if es.isAppOfArity ``HAdd.hAdd 6 then
      let a := es.getArg! 4
      let b := es.getArg! 5
      isNatNonnegExpr a natFVars && isNatNonnegExpr b natFVars &&
      (isProvablyNonzeroExpr a guards natFVars || isProvablyNonzeroExpr b guards natFVars)
    else if es.isApp then
      let fn := es.getAppFn
      if fn.isConst then
        let n := fn.constName!
        n == `Real.exp || n == `Complex.exp || n == `Nat.centralBinom || n == `Nat.factorial
      else false
    else false

private partial def collectDivDenominators (e : Expr) : Array Expr :=
  let e := e.consumeMData
  let here : Array Expr :=
    if e.isAppOfArity ``HDiv.hDiv 6 then #[e.getArg! 5]
    else if e.isAppOfArity `Div.div 4 then #[e.getArg! 3]
    else if e.isAppOfArity ``Nat.div 2 then #[e.getArg! 1]
    else if e.isAppOfArity ``Int.tdiv 2 then #[e.getArg! 1]
    else if e.isAppOfArity ``Int.ediv 2 then #[e.getArg! 1]
    else #[]
  match e with
  | .app f a => here ++ collectDivDenominators f ++ collectDivDenominators a
  | .lam _ t b _ => here ++ collectDivDenominators t ++ collectDivDenominators b
  | .forallE _ t b _ => here ++ collectDivDenominators t ++ collectDivDenominators b
  | .letE _ t v b _ => here ++ collectDivDenominators t ++ collectDivDenominators v ++ collectDivDenominators b
  | _ => here

private def findUnguardedDivDenominators (type : Expr) : MetaM (Array String) :=
  forallTelescope type fun xs body => do
    let mut guards : Array Expr := #[]
    let mut natFVars : Array FVarId := #[]
    for x in xs do
      let ldecl ← x.fvarId!.getDecl
      let ty := ldecl.type.consumeMData
      if ty.isConstOf ``Nat then
        natFVars := natFVars.push x.fvarId!
      else if ty.isConstOf `PNat then
        natFVars := natFVars.push x.fvarId!
        guards := guards.push x
      else if ty.isAppOfArity ``Fin 1 then
        guards := guards.push (stripCasts (ty.getArg! 0))
      guards := guards ++ extractNonzeroGuards ty
    let dens := collectDivDenominators body
    let mut unguarded : Array String := #[]
    for d in dens do
      if isProvablyNonzeroExpr d guards natFVars then
        continue
      let fmt ← ppExpr d
      let s := fmt.pretty
      if !unguarded.contains s then
        unguarded := unguarded.push s
    return unguarded

def auditDecl (declName : Name) : CommandElabM (List AuditFinding) := do
  let env ← getEnv
  let some cinfo := env.find? declName
    | throwError m!"[LeanMetaAudit] Bildirim bulunamadi: {declName}"

  let mut findings : List AuditFinding := []

  let axioms ← liftCoreM <| Lean.collectAxioms declName
  if axioms.contains ``sorryAx then
    findings := findings.concat {
      ruleId := "INV-09A"
      severity := "CRITICAL"
      message := "Bildirim sorryAx aksiyomuna bagimli."
    }
  if axioms.contains `Lean.ofReduceBool || axioms.contains `Lean.trustCompiler then
    findings := findings.concat {
      ruleId := "INV-09A"
      severity := "CRITICAL"
      message := "Bildirim native_decide / derleyici guven aksiyomu (ofReduceBool/trustCompiler) iceriyor."
    }

  let tConsts := collectTypeConsts cinfo.type

  if tConsts.contains `Set.ncard &&
     !(hasAny tConsts [`Set.Finite, `Finite, `Fintype]) then
    findings := findings.concat {
      ruleId := "INV-08A"
      severity := "HIGH"
      message := "Tip ifadesinde Set.ncard var ancak Set.Finite/Finite/Fintype korumasi gorunmuyor."
    }

  if hasNatSubExpr cinfo.type &&
     !(hasAny tConsts [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Nat.le, ``Nat.lt, `NeZero, `Pos, `Nat.Prime, `Nat.Composite]) then
    findings := findings.concat {
      ruleId := "INV-08B"
      severity := "MEDIUM"
      message := "Tip ifadesinde Nat.sub var ancak siralama/pozitiflik korumasi gorunmuyor."
    }

  if (hasAny tConsts [`InfSet.sInf, `SupSet.sSup]) &&
     !(hasAny tConsts [`Set.Nonempty, `BddBelow, `BddAbove]) then
    findings := findings.concat {
      ruleId := "INV-08C"
      severity := "HIGH"
      message := "Tip ifadesinde sInf/sSup var ancak Set.Nonempty veya sinirlilik korumasi gorunmuyor."
    }

  let unguardedDens ← liftTermElabM <| findUnguardedDivDenominators cinfo.type
  if !unguardedDens.isEmpty then
    let joined := String.intercalate ", " unguardedDens.toList
    findings := findings.concat {
      ruleId := "INV-08E"
      severity := "HIGH"
      message := s!"Payda-duyarli bolme denetimi: korumasiz payda(lar) = [{joined}] (x / 0 = 0 cop deger riski)."
    }

  return findings

elab "#audit_conjecture " id:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverload id
  let findings ← auditDecl declName
  if findings.isEmpty then
    logInfo m!"[LeanMetaAudit] {declName}: INV-08A..C, INV-08E ve INV-09A statik uyarisi yok."
  else
    for f in findings do
      logWarning m!"[{f.ruleId}][{f.severity}] {declName}: {f.message}"

section CompileTimeSelfTests

private theorem selfTest_unguarded_div (n : Nat) : 1 / n = 1 / n := rfl
private theorem selfTest_ge_guard (n : Nat) (_h : n ≥ 1) : 1 / (2 * n) = 1 / (2 * n) := rfl
private theorem selfTest_fin_guard (n : Nat) (_i : Fin n) : 1 / n = 1 / n := rfl
private theorem selfTest_structural_succ (n i : Nat) :
    1 / ((n + 1) * (4 * i + 1)) = 1 / ((n + 1) * (4 * i + 1)) := rfl
private theorem selfTest_unguarded_sub (n : Nat) : n - 1 = n - 1 := rfl

#eval show CommandElabM Unit from do
  let f1 ← auditDecl ``selfTest_unguarded_div
  unless f1.map (·.ruleId) == ["INV-08E"] do
    throwError m!"selfTest_unguarded_div beklenen [INV-08E], alinan: {repr f1}"
  let f2 ← auditDecl ``selfTest_ge_guard
  unless f2.isEmpty do
    throwError m!"selfTest_ge_guard beklenen [], alinan: {repr f2}"
  let f3 ← auditDecl ``selfTest_fin_guard
  unless f3.isEmpty do
    throwError m!"selfTest_fin_guard beklenen [], alinan: {repr f3}"
  let f4 ← auditDecl ``selfTest_structural_succ
  unless f4.isEmpty do
    throwError m!"selfTest_structural_succ beklenen [], alinan: {repr f4}"
  let f5 ← auditDecl ``selfTest_unguarded_sub
  unless f5.map (·.ruleId) == ["INV-08B"] do
    throwError m!"selfTest_unguarded_sub beklenen [INV-08B], alinan: {repr f5}"

end CompileTimeSelfTests

end LeanMetaAudit
