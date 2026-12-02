/-
  Annex D.6 (SvelteRender): well-formed instances. `WF P n x` says that `x` is an instance of the
  node `n` as `mount` and `update` build them: the same construct, and for each block the content
  of the branch it records. Instances of components and render tags refer to the body of the
  component or snippet in the program `P`. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Semantics

namespace SvelteRender

open SvelteCore

variable {V : Type}

mutual
/-- `x` is an instance of node `n` (see the file header) (sec-annex-d-render-theorems). -/
inductive WF (P : Prog) : RNode → Inst V → Prop
  | text {ps : List TPart} {id : NodeId} {s : String} : WF P (.text ps) (.text id s)
  | html {e : Js} {id : NodeId} {v : V} {s : String} : WF P (.html e) (.raw id v s)
  | element {ns : Ns} {tag : String} {as : List RAttr} {cs : List RNode} {id : NodeId}
      {ns' : Ns} {tag' : String} {d : EData V} {ci : List (Inst V)} :
      WFs P cs ci → WF P (.element ns tag as cs) (.elem id ns' tag' d ci)
  | dynNone {ns : Ns} {te : Js} {as : List RAttr} {cs : List RNode} :
      WF P (.dynamic ns te as cs) (.dyn none [])
  | dynSome {ns : Ns} {te : Js} {as : List RAttr} {cs : List RNode} {t : String} {id : NodeId}
      {ns' : Ns} {tag' : String} {d : EData V} {ci : List (Inst V)} :
      WFs P cs ci → WF P (.dynamic ns te as cs) (.dyn (some t) [.elem id ns' tag' d ci])
  | ifT {t : Js} {c a : List RNode} {ci : List (Inst V)} :
      WFs P c ci → WF P (.ifb t c a) (.ifb true ci)
  | ifF {t : Js} {c a : List RNode} {ci : List (Inst V)} :
      WFs P a ci → WF P (.ifb t c a) (.ifb false ci)
  | eachFb {coll : Js} {ctx : Option Js} {idx : Option String} {key : Option Js}
      {body fb : List RNode} {items fbI : List (Inst V)} :
      WFItems P body items → WFs P fb fbI →
      WF P (.each coll ctx idx key body fb) (.each items true fbI)
  | each {coll : Js} {ctx : Option Js} {idx : Option String} {key : Option Js}
      {body fb : List RNode} {items fbI : List (Inst V)} :
      WFItems P body items → WF P (.each coll ctx idx key body fb) (.each items false fbI)
  | key {e : Js} {body : List RNode} {k : V} {c : List (Inst V)} :
      WFs P body c → WF P (.key e body) (.key k c)
  | await0 {e : Js} {pend tb cb : List RNode} {tp cp : Option Js} {h : Bool} {c : List (Inst V)} :
      WFs P pend c → WF P (.await e pend tp tb cp cb h) (.await 0 c)
  | await1 {e : Js} {pend tb cb : List RNode} {tp cp : Option Js} {h : Bool} {c : List (Inst V)} :
      WFs P tb c → WF P (.await e pend tp tb cp cb h) (.await 1 c)
  | await2 {e : Js} {pend tb cb : List RNode} {tp cp : Option Js} {h : Bool} {c : List (Inst V)} :
      WFs P cb c → WF P (.await e pend tp tb cp cb h) (.await 2 c)
  | snippet {n : String} {sid : Nat} : WF P (.snippet n sid) .none
  | constTag {pa i : Js} : WF P (.constTag pa i) .none
  | renderNone {f : String} {args : List Js} {o : Bool} : WF P (.render f args o) .none
  | renderCall {f : String} {args : List Js} {o : Bool} {sid : Nat} {c : List (Inst V)} :
      (∀ d, P.snip sid = some d → WFs P d.body c) → WF P (.render f args o) (.call sid c)
  | comp {name : String} {pr : List (String × AVal)} {sn : List (String × Nat)}
      {c : List (Inst V)} :
      (∀ d, P.comp name = some d → WFs P d.body c) → WF P (.comp name pr sn) (.comp c)
  | boundary {f : Option Nat} {cs : List RNode} {c : List (Inst V)} :
      WFs P cs c → WF P (.boundary f cs) (.boundary none c)
  | boundaryFailed {f : Option Nat} {cs : List RNode} {e : V} {c : List (Inst V)} :
      (∀ sid d, f = some sid → P.snip sid = some d → WFs P d.body c) →
      WF P (.boundary f cs) (.boundary (some e) c)

/-- `xs` are the instances of the nodes `ns`, in order (sec-annex-d-render-theorems). -/
inductive WFs (P : Prog) : List RNode → List (Inst V) → Prop
  | nil : WFs P [] []
  | cons {n : RNode} {ns : List RNode} {x : Inst V} {xs : List (Inst V)} :
      WF P n x → WFs P ns xs → WFs P (n :: ns) (x :: xs)

/-- `items` are each items whose contents are instances of `body` (sec-annex-d-render-theorems). -/
inductive WFItems (P : Prog) : List RNode → List (Inst V) → Prop
  | nil {body : List RNode} : WFItems P body []
  | cons {body : List RNode} {k : V} {c : List (Inst V)} {is : List (Inst V)} :
      WFs P body c → WFItems P body is → WFItems P body (.item k c :: is)
end

end SvelteRender
