/-
  Annex D.7 (SvelteSSR), work package 00-front-15: what the document specifies as the server output of a component
  (conformance.profile.ssr, sec-ssr-output, sec-ssr-construct-output).

  `Spec P H sel j w r w'` says that the step `j` of server rendering, which starts in the state `w`, ends with the result
  `r` in the state `w'`. It has one or a few rules for each construct, which follow the server clauses of the construct.
  The result is not text: it is a list of nodes for the body, a list of nodes for the head and the last title (`Out`), or an
  exception. There are no hydration markers, buffers or bounds in it. `sel` is the value of the `select` around the step
  (html.select.server).

  `ser` is the HTML text of nodes, and `Marks xs ys` says that `ys` is `xs` with additional comments, which is all that the
  implementation may add (ssr.output.markers).
-/
import SvelteSSR.Pkg00Front15

namespace SvelteSSR.Pkg00Front15

open SvelteCore SvelteRender SvelteSSR
open SvelteSSR.Pkg11Bindings04 (BItem BExpr BCtx Start Sel childSel)

set_option autoImplicit false

variable {V σ : Type}

/-- A node of the server output. -/
abbrev N := DNode Unit

/-! ## Text and markup of nodes -/

mutual
/-- The text of a node (html, `textContent`), where markup of `{@html}` gives the text `pl`. -/
def flat (pl : Str → Str) : N → Str
  | .text d => d
  | .comment _ => []
  | .element _ _ _ _ cs => flatL pl cs
  | .raw h => pl h

/-- The text of nodes. -/
def flatL (pl : Str → Str) : List N → Str
  | [] => []
  | x :: xs => flat pl x ++ flatL pl xs
end

/-- A text node, none for the empty text. -/
def txt (s : Str) : List N := if s = [] then [] else [.text s]

/-- The nodes of `{@html}` and of a raw snippet with the String `s`: its markup, verbatim (html-tag.server, snippet.raw.server). -/
def rawN (s : Str) : List N := if s = [] then [] else [.raw s]

/-- Whether the HTML parser drops a line feed after the start tag of the element (markup.whitespace.pre-newline,
    html.textarea.server). -/
def dropsLF (ns : Ns) (n : Str) : Bool := ns == .html && (n == "pre".toList || n == "textarea".toList)

/-- The line feed that is added before a content that starts with one. -/
def guard (ns : Ns) (n : Str) (k : Str) : Str := if dropsLF ns n && k.head? == some '\n' then '\n' :: k else k

/-- A start tag. -/
def openTag (n : Str) (as : List (Str × Str)) : Str := '<' :: n ++ serAttrs as ++ ['>']

/-- An end tag. -/
def closeTag (n : Str) : Str := '<' :: '/' :: n ++ ['>']

mutual
/-- The HTML text of a node (text.server.escape, attr.server.escape, markup.element.server, markup.element.server-raw,
    html-tag.server). It is `serNode`, but for the line feed of a `textarea` and of markup at the start of a `pre`. -/
def ser : N → Str
  | .text d => escText d
  | .comment d => ['<', '!', '-', '-'] ++ d ++ ['-', '-', '>']
  | .raw h => h
  | .element ns n as _ cs =>
    openTag n as ++
      (if voidIn ns n then [] else (if rawIn ns n then rawText cs else guard ns n (serL cs)) ++ closeTag n)

/-- The HTML text of nodes. -/
def serL : List N → Str
  | [] => []
  | x :: xs => ser x ++ serL xs
end

/-- Whether `<!--` in the content of the element starts a comment: not in a void element, which has no content, in a raw
    text element, nor in a `textarea` or `title`, whose content the HTML parser reads as text. -/
def commentsIn (ns : Ns) (n : Str) : Bool :=
  !voidIn ns n && !rawIn ns n && !(ns == .html && (n == "title".toList || n == "textarea".toList))

/-- The second list is the first one with additional comments (ssr.output.markers): at any places where the HTML parser reads
    `<!--` as the start of a comment, and with a data that ends where the comment ends (`commentOK`). -/
inductive Marks : List N → List N → Prop where
  | nil : Marks [] []
  | extra (d : Str) {xs ys : List N} : commentOK d = true → Marks xs ys → Marks xs (.comment d :: ys)
  | same (x : N) {xs ys : List N} : Marks xs ys → Marks (x :: xs) (x :: ys)
  | elem (ns : Ns) (n : Str) (as : List (Str × Str)) (ls : List Unit) {cs ds xs ys : List N} :
      commentsIn ns n = true → Marks cs ds → Marks xs ys → Marks (.element ns n as ls cs :: xs) (.element ns n as ls ds :: ys)

/-! ## Results -/

/-- What a step adds to the output: nodes of the body, nodes of the head, and the last title (sec-ssr-output). -/
structure Out where
  nodes : List N := []
  heads : List N := []
  title : Option Str := none

/-- The output of a step followed by that of a later one: the later title replaces the earlier one
    (svelte-head.title.server). -/
def Out.app (a b : Out) : Out := ⟨a.nodes ++ b.nodes, a.heads ++ b.heads, b.title.or a.title⟩

/-- The output with other nodes for the body. -/
def Out.on (f : List N → List N) (a : Out) : Out := { a with nodes := f a.nodes }

/-- The output of the content of `svelte:head` (svelte-head.server): nothing for the body; the head content of the
    components in it comes after its own (svelte-head.server.order). -/
def Out.toHead (a : Out) : Out := ⟨[], a.nodes ++ a.heads, a.title⟩

/-- How a step ends: with its output, or with an exception. -/
inductive Res (V : Type) where
  | ok (o : Out)
  | throw (v : V)

/-- The result with another output; an exception stays. -/
def Res.map (f : Out → Out) : Res V → Res V
  | .ok o => .ok (f o)
  | .throw v => .throw v

/-- The nodes of a component element's wrapper (css.custom-property.server). -/
def wrapN (ns : Ns) (ds : Str) (kids : List N) : List N :=
  let e := wrapper ns ds
  [.element e.1 e.2.1 e.2.2 [] kids]

/-- The content that a start tag gives (`Kids.given`). -/
def givenN (name : String) (c : String × Bool) : List N :=
  if c.2 then txt (givenText name c) else rawN (givenText name c)

/-! ## The order of a fragment -/

/-- Whether a node is a `svelte:head` element. -/
def isHead : Nd → Bool
  | .head _ => true
  | _ => false

/-- Whether a node is a title element of a `svelte:head`. -/
def isTitleNd : Nd → Bool
  | .title _ => true
  | _ => false

/-- The nodes of a fragment in the server evaluation order (sec-ssr-execution): first the `svelte:head` element
    (svelte-head.hoisted), last the title elements. -/
def order (ns : List Nd) : List Nd :=
  ns.filter isHead ++ ns.filter (fun n => !isHead n && !isTitleNd n) ++ ns.filter isTitleNd

/-- The nodes that give no output and are not evaluated at their place: tags whose bindings are in the scope of the
    fragment, snippet blocks, and the special elements without server output (svelte-window.server,
    svelte-document.server, svelte-body.server). -/
def isQuiet : Nd → Bool
  | .const _ _ | .decl _ | .snippet _ _ | .silent _ => true
  | _ => false

/-! ## Boundaries -/

/-- What a boundary renders first: its `pending` snippet if it has one, which is neither undefined nor null
    (svelte-boundary.server.pending, svelte-boundary.server.pending-nullish), otherwise its content. -/
def inner (H : Host V σ) (own : Nat) (sc : Scope V) (kids : List Nd) : Option V → Job V
  | some p => if H.S.nullish p then .frag own sc kids else .call p []
  | none => .frag own sc kids

/-- The snippet and the function with which a boundary handles an exception: none if the `failed` property is falsy or
    `render` has no `transformError` option (svelte-boundary.server.no-failed, svelte-boundary.server.default-rethrow). -/
def handler (H : Host V σ) : Option V → Option (V × (V → Mo σ V V))
  | some f => if H.S.truthy f then H.transform.map (f, ·) else none
  | none => none

/-! ## The specification -/

variable (P : Prog) (H : Host V σ)

/-- What server rendering gives (sec-renderinstance, sec-ssr-construct-output). -/
inductive Spec : Option (Sel V) → Job V → World σ → Res V → World σ → Prop where
  -- a fragment: its tags, then its nodes in the server evaluation order (sec-ssr-execution)
  | frag_throw {sel own sc ns w v s} : fragSc H own sc ns w.st = (.error (.js v), s) →
      Spec sel (.frag own sc ns) w (.throw v) (w.put s)
  | frag {sel own sc ns w sc' s r w'} : fragSc H own sc ns w.st = (.ok sc', s) →
      Spec sel (.nodes own sc' (order ns)) (w.put s) r w' → Spec sel (.frag own sc ns) w r w'
  | nil {sel own sc w} : Spec sel (.nodes own sc []) w (.ok {}) w
  | cons_throw {sel own sc n ns w v w'} : Spec sel (.node own sc n) w (.throw v) w' →
      Spec sel (.nodes own sc (n :: ns)) w (.throw v) w'
  | cons {sel own sc n ns w a w1 r w2} : Spec sel (.node own sc n) w (.ok a) w1 →
      Spec sel (.nodes own sc ns) w1 r w2 → Spec sel (.nodes own sc (n :: ns)) w (r.map a.app) w2
  | quiet {sel own sc n w} : isQuiet n = true → Spec sel (.node own sc n) w (.ok {}) w
  -- text and expression tags (markup.expression-tag.server), comments (markup.comment.removed)
  | text_throw {sel own sc ps w v s} : run H sc ps w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.text ps)) w (.throw v) (w.put s)
  | text {sel own sc ps w t s} : run H sc ps w.st = (.ok t, s) →
      Spec sel (.node own sc (.text ps)) w (.ok { nodes := txt t.toList }) (w.put s)
  | comment {sel own sc d w} : Spec sel (.node own sc (.comment d)) w (.ok { nodes := [.comment d] }) w
  -- {@html} (html-tag.server)
  | html_throw {sel own sc e w v s} : run H sc [.expr e] w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.html e)) w (.throw v) (w.put s)
  | html {sel own sc e w t s} : run H sc [.expr e] w.st = (.ok t, s) →
      Spec sel (.node own sc (.html e)) w (.ok { nodes := rawN t.toList }) (w.put s)
  -- elements (markup.element.server) and svelte:element (svelte-element.server)
  | elem {sel own sc ns name items hash kids w r w'} : Spec sel (.elem own sc ns name false items hash kids) w r w' →
      Spec sel (.node own sc (.elem ns name items hash kids)) w r w'
  | dyn_throw {sel own sc ns e items hash kids w v s} : H.ev sc e w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.dyn ns e items hash kids)) w (.throw v) (w.put s)
  | dyn_none {sel own sc ns e items hash kids w v s} : H.ev sc e w.st = (.ok v, s) → H.S.truthy v = false →
      Spec sel (.node own sc (.dyn ns e items hash kids)) w (.ok {}) (w.put s)
  | dyn_tag {sel own sc ns e items hash kids w v s u s'} : H.ev sc e w.st = (.ok v, s) → H.S.truthy v = true →
      tagName H v s = (.error (.js u), s') →
      Spec sel (.node own sc (.dyn ns e items hash kids)) w (.throw u) (w.put s')
  | dyn {sel own sc ns e items hash kids w v s t s' r w'} : H.ev sc e w.st = (.ok v, s) → H.S.truthy v = true →
      tagName H v s = (.ok t, s') →
      Spec sel (.elem own sc (creationNs ns t) (normTag (creationNs ns t) t) true items hash kids) (w.put s') r w' →
      Spec sel (.node own sc (.dyn ns e items hash kids)) w r w'
  -- the start tag, and the content that `kidsOf` tells
  | tag_throw {sel own sc ns name d items hash kids w v s} : tag H ns name d items sc w.st = (.error (.js v), s) →
      Spec sel (.elem own sc ns name d items hash kids) w (.throw v) (w.put s)
  | void {sel own sc ns name d items hash kids w t s} : tag H ns name d items sc w.st = (.ok t, s) →
      kidsOf ns name t kids = .void →
      Spec sel (.elem own sc ns name d items hash kids) w
        (.ok { nodes := [.element ns name.toList (attrsOf name hash t (chosen H.S name sel t none)) [] []] }) (w.put s)
  | given {sel own sc ns name d items hash kids w t s c} : tag H ns name d items sc w.st = (.ok t, s) →
      kidsOf ns name t kids = .given c →
      Spec sel (.elem own sc ns name d items hash kids) w
        (.ok { nodes := [.element ns name.toList (attrsOf name hash t (chosen H.S name sel t none)) []
          (givenN name c)] }) (w.put s)
  | parts_throw {sel own sc ns name d items hash kids w t s ps v s'} : tag H ns name d items sc w.st = (.ok t, s) →
      kidsOf ns name t kids = .parts ps → runVal H sc ps s = (.error (.js v), s') →
      Spec sel (.elem own sc ns name d items hash kids) w (.throw v) (w.put s')
  | parts {sel own sc ns name d items hash kids w t s ps u v s'} : tag H ns name d items sc w.st = (.ok t, s) →
      kidsOf ns name t kids = .parts ps → runVal H sc ps s = (.ok (u, v), s') →
      Spec sel (.elem own sc ns name d items hash kids) w
        (.ok { nodes := [.element ns name.toList (attrsOf name hash t (chosen H.S name sel t (some v))) []
          (txt u.toList)] }) (w.put s')
  | plain {sel own sc ns name d items hash kids w t s r w'} : tag H ns name d items sc w.st = (.ok t, s) →
      kidsOf ns name t kids = .plain → Spec sel (.frag own sc kids) (w.put s) r w' →
      Spec sel (.elem own sc ns name d items hash kids) w (r.map (Out.on fun ks =>
        [.element ns name.toList (attrsOf name hash t (chosen H.S name sel t none)) [] (txt (flatL H.plain ks))])) w'
  | nodes {sel own sc ns name d items hash kids w t s r w'} : tag H ns name d items sc w.st = (.ok t, s) →
      kidsOf ns name t kids = .nodes →
      Spec (childSel H.S name t sel) (.frag own sc kids) (w.put s) r w' →
      Spec sel (.elem own sc ns name d items hash kids) w (r.map (Out.on fun ks =>
        [.element ns name.toList (attrsOf name hash t (chosen H.S name sel t none)) [] ks])) w'
  -- {#if} (if.server)
  | if_throw {sel own sc e a b w v s} : H.ev sc e w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.ifb e a b)) w (.throw v) (w.put s)
  | if_true {sel own sc e a b w v s r w'} : H.ev sc e w.st = (.ok v, s) → H.S.truthy v = true →
      Spec sel (.frag own sc a) (w.put s) r w' → Spec sel (.node own sc (.ifb e a b)) w r w'
  | if_false {sel own sc e a b w v s r w'} : H.ev sc e w.st = (.ok v, s) → H.S.truthy v = false →
      Spec sel (.frag own sc b) (w.put s) r w' → Spec sel (.node own sc (.ifb e a b)) w r w'
  -- {#each} (each.server, each.server.key)
  | each_throw {sel own sc e c i k b f w v s} : H.ev sc e w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.each e c i k b f)) w (.throw v) (w.put s)
  | each_list {sel own sc e c i k b f w v s u s'} : H.ev sc e w.st = (.ok v, s) → H.list v s = (.error (.js u), s') →
      Spec sel (.node own sc (.each e c i k b f)) w (.throw u) (w.put s')
  | each_else {sel own sc e c i k b f w v s s' r w'} : H.ev sc e w.st = (.ok v, s) → H.list v s = (.ok [], s') →
      Spec sel (.frag own sc f) (w.put s') r w' → Spec sel (.node own sc (.each e c i k b f)) w r w'
  | each {sel own sc e c i k b f w v s x xs s' r w'} : H.ev sc e w.st = (.ok v, s) →
      H.list v s = (.ok (x :: xs), s') → Spec sel (.rows own sc c i b (x :: xs) 0) (w.put s') r w' →
      Spec sel (.node own sc (.each e c i k b f)) w r w'
  | rows_nil {sel own sc c i b j w} : Spec sel (.rows own sc c i b [] j) w (.ok {}) w
  | rows_bind {sel own sc c i b x xs j w v s} : itemSc H sc c i x j w.st = (.error (.js v), s) →
      Spec sel (.rows own sc c i b (x :: xs) j) w (.throw v) (w.put s)
  | rows_throw {sel own sc c i b x xs j w sc' s v w'} : itemSc H sc c i x j w.st = (.ok sc', s) →
      Spec sel (.frag own sc' b) (w.put s) (.throw v) w' → Spec sel (.rows own sc c i b (x :: xs) j) w (.throw v) w'
  | rows {sel own sc c i b x xs j w sc' s a w1 r w2} : itemSc H sc c i x j w.st = (.ok sc', s) →
      Spec sel (.frag own sc' b) (w.put s) (.ok a) w1 → Spec sel (.rows own sc c i b xs (j + 1)) w1 r w2 →
      Spec sel (.rows own sc c i b (x :: xs) j) w (r.map a.app) w2
  -- {#key} (key.server, key.server.no-evaluation)
  | key {sel own sc e b w r w'} : Spec sel (.frag own sc b) w r w' → Spec sel (.node own sc (.key e b)) w r w'
  -- {#await} (await.server.pending, await.server.value, await.server.rejection)
  | await_throw {sel own sc e p tp tb cp cb w v s} : H.ev sc e w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.await e p tp tb cp cb)) w (.throw v) (w.put s)
  | await_call {sel own sc e p tp tb cp cb w v s u s'} : H.ev sc e w.st = (.ok v, s) → H.S.isThenable v = true →
      H.ignore v s = (.error (.js u), s') → Spec sel (.node own sc (.await e p tp tb cp cb)) w (.throw u) (w.put s')
  | await_pending {sel own sc e p tp tb cp cb w v s s' r w'} : H.ev sc e w.st = (.ok v, s) →
      H.S.isThenable v = true → H.ignore v s = (.ok (), s') → Spec sel (.frag own sc p) (w.put s') r w' →
      Spec sel (.node own sc (.await e p tp tb cp cb)) w r w'
  | await_bind {sel own sc e p tp tb cp cb w v s u s'} : H.ev sc e w.st = (.ok v, s) → H.S.isThenable v = false →
      patSc H sc tp v s = (.error (.js u), s') → Spec sel (.node own sc (.await e p tp tb cp cb)) w (.throw u) (w.put s')
  | await_then {sel own sc e p tp tb cp cb w v s sc' s' r w'} : H.ev sc e w.st = (.ok v, s) →
      H.S.isThenable v = false → patSc H sc tp v s = (.ok sc', s') → Spec sel (.frag own sc' tb) (w.put s') r w' →
      Spec sel (.node own sc (.await e p tp tb cp cb)) w r w'
  -- {@debug} (debug.server)
  | debug_throw {sel own sc es w v s} : evs H sc es w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.debug es)) w (.throw v) (w.put s)
  | debug_log {sel own sc es w vs s v s'} : evs H sc es w.st = (.ok vs, s) → H.log vs s = (.error (.js v), s') →
      Spec sel (.node own sc (.debug es)) w (.throw v) (w.put s')
  | debug {sel own sc es w vs s s'} : evs H sc es w.st = (.ok vs, s) → H.log vs s = (.ok (), s') →
      Spec sel (.node own sc (.debug es)) w (.ok {}) (w.put s')
  -- {@render} (render.server) and snippets (snippet.server, snippet.raw.server)
  | render_throw {sel own sc f as o w v s} : target H sc f as o w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.render f as o)) w (.throw v) (w.put s)
  | render_none {sel own sc f as o w s} : target H sc f as o w.st = (.ok none, s) →
      Spec sel (.node own sc (.render f as o)) w (.ok {}) (w.put s)
  | render {sel own sc f as o w v vs s r w'} : target H sc f as o w.st = (.ok (some (v, vs)), s) →
      Spec sel (.call v vs) (w.put s) r w' → Spec sel (.node own sc (.render f as o)) w r w'
  | call_bind {sel v vs w sid own clo d u s} : H.snip? v = some (sid, own, clo) → P.snips[sid]? = some d →
      snipSc H own clo d vs w.st = (.error (.js u), s) → Spec sel (.call v vs) w (.throw u) (w.put s)
  | call {sel v vs w sid own clo d sc' s r w'} : H.snip? v = some (sid, own, clo) → P.snips[sid]? = some d →
      snipSc H own clo d vs w.st = (.ok sc', s) → Spec sel (.frag own sc' d.body) (w.put s) r w' →
      Spec sel (.call v vs) w r w'
  | raw_throw {sel v vs w f u s} : H.snip? v = none → H.raw? v = some f → rawHtml f vs w.st = (.error (.js u), s) →
      Spec sel (.call v vs) w (.throw u) (w.put s)
  | raw {sel v vs w f t s} : H.snip? v = none → H.raw? v = some f → rawHtml f vs w.st = (.ok t, s) →
      Spec sel (.call v vs) w (.ok { nodes := rawN t }) (w.put s)
  | call_not {sel v vs w} : H.snip? v = none → H.raw? v = none → Spec sel (.call v vs) w (.throw (H.notFn v)) w
  -- component elements (sec-component-instantiation-server, component.dynamic.server)
  | comp_name {sel own sc c d is ss k w v s} : callee H sc c d w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.comp c d is ss k)) w (.throw v) (w.put s)
  | comp_none {sel own sc c d is ss k w s} : callee H sc c d w.st = (.ok none, s) →
      Spec sel (.node own sc (.comp c d is ss k)) w (.ok {}) (w.put s)
  | comp_props {sel own sc c d is ss k w cid s v s'} : callee H sc c d w.st = (.ok (some cid), s) →
      props H own sc is ss k s = (.error (.js v), s') → Spec sel (.node own sc (.comp c d is ss k)) w (.throw v) (w.put s')
  | comp {sel own sc c d is ss k w cid s ps bs s' r w'} : callee H sc c d w.st = (.ok (some cid), s) →
      props H own sc is ss k s = (.ok (ps, bs), s') → Spec sel (.inst cid ps own sc bs) (w.put s') r w' →
      Spec sel (.node own sc (.comp c d is ss k)) w r w'
  -- slot elements of legacy components: the content of the slot with the props of the element, or the fallback
  | slot_throw {sel own sc n is fb w v s} : attrProps H sc is [] w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.slot n is fb)) w (.throw v) (w.put s)
  | slot {sel own sc n is fb w ps s c r w'} : attrProps H sc is [] w.st = (.ok ps, s) → H.slotOf sc n = some c →
      Spec sel (.call c [H.obj ps]) (w.put s) r w' → Spec sel (.node own sc (.slot n is fb)) w r w'
  | slot_none {sel own sc n is fb w ps s r w'} : attrProps H sc is [] w.st = (.ok ps, s) → H.slotOf sc n = none →
      Spec sel (.frag own sc fb) (w.put s) r w' → Spec sel (.node own sc (.slot n is fb)) w r w'
  -- custom properties (css.custom-property.server)
  | wrap_throw {sel own sc g ps ks w v s} : customProps H sc ps w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.wrap g ps ks)) w (.throw v) (w.put s)
  | wrap {sel own sc g ps ks w ds s r w'} : customProps H sc ps w.st = (.ok ds, s) →
      Spec sel (.nodes own sc ks) (w.put s) r w' →
      Spec sel (.node own sc (.wrap g ps ks)) w (r.map (Out.on (wrapN g ds))) w'
  -- an instance: its script, its template, the values of its bindable props (sec-renderinstance, bindable.server.writeback)
  | script_throw {sel cid ps own psc bs w d v s} : P.comps[cid]? = some d →
      H.script cid w.next ps w.st = (.error (.js v), s) →
      Spec sel (.inst cid ps own psc bs) w (.throw v) ((w.enter cid d.css.isSome).put s)
  | inst_throw {sel cid ps own psc bs w d sc s v w'} : P.comps[cid]? = some d →
      H.script cid w.next ps w.st = (.ok sc, s) →
      Spec sel (.tmpl w.next sc d.body) ((w.enter cid d.css.isSome).put s) (.throw v) w' →
      Spec sel (.inst cid ps own psc bs) w (.throw v) w'
  | after_throw {sel cid ps own psc bs w d sc s o w' v s'} : P.comps[cid]? = some d →
      H.script cid w.next ps w.st = (.ok sc, s) →
      Spec sel (.tmpl w.next sc d.body) ((w.enter cid d.css.isSome).put s) (.ok o) w' →
      after H cid sc psc bs w'.st = (.error (.js v), s') → Spec sel (.inst cid ps own psc bs) w (.throw v) (w'.put s')
  | inst {sel cid ps own psc bs w d sc s o w' on s'} : P.comps[cid]? = some d →
      H.script cid w.next ps w.st = (.ok sc, s) →
      Spec sel (.tmpl w.next sc d.body) ((w.enter cid d.css.isSome).put s) (.ok o) w' →
      after H cid sc psc bs w'.st = (.ok on, s') →
      Spec sel (.inst cid ps own psc bs) w (.ok o) ((w'.put s').assigned own on)
  -- a template: the output is that of a rendering during which no binding of the instance was assigned (ssr.bind.rerender)
  | tmpl_throw {sel own sc b w v w'} : Spec sel (.frag own sc b) (w.fresh own) (.throw v) w' →
      Spec sel (.tmpl own sc b) w (.throw v) w'
  | tmpl {sel own sc b w o w'} : Spec sel (.frag own sc b) (w.fresh own) (.ok o) w' → own ∉ w'.dirty →
      Spec sel (.tmpl own sc b) w (.ok o) w'
  | again {sel own sc b w o w1 r w2} : Spec sel (.frag own sc b) (w.fresh own) (.ok o) w1 → own ∈ w1.dirty →
      Spec sel (.tmpl own sc b) w1 r w2 → Spec sel (.tmpl own sc b) w r w2
  -- svelte:boundary (sec-svelte-boundary-server)
  | failed_throw {sel own sc p f ks w v s} : sprop H own sc f w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.boundary p f ks)) w (.throw v) (w.put s)
  | pending_throw {sel own sc p f ks w fv s v s'} : sprop H own sc f w.st = (.ok fv, s) →
      sprop H own sc p s = (.error (.js v), s') → Spec sel (.node own sc (.boundary p f ks)) w (.throw v) (w.put s')
  | boundary {sel own sc p f ks w fv s pv s' o w'} : sprop H own sc f w.st = (.ok fv, s) →
      sprop H own sc p s = (.ok pv, s') → Spec sel (inner H own sc ks pv) (w.put s') (.ok o) w' →
      Spec sel (.node own sc (.boundary p f ks)) w (.ok o) w'
  | rethrow {sel own sc p f ks w fv s pv s' e w'} : sprop H own sc f w.st = (.ok fv, s) →
      sprop H own sc p s = (.ok pv, s') → Spec sel (inner H own sc ks pv) (w.put s') (.throw e) w' →
      handler H fv = none → Spec sel (.node own sc (.boundary p f ks)) w (.throw e) w'
  | transform_throw {sel own sc p f ks w fv s pv s' e w' g tr u s2} : sprop H own sc f w.st = (.ok fv, s) →
      sprop H own sc p s = (.ok pv, s') → Spec sel (inner H own sc ks pv) (w.put s') (.throw e) w' →
      handler H fv = some (g, tr) → tr e w'.st = (.error (.js u), s2) →
      Spec sel (.node own sc (.boundary p f ks)) w (.throw u) (w'.put s2)
  | failed {sel own sc p f ks w fv s pv s' e w' g tr u s2 r w2} : sprop H own sc f w.st = (.ok fv, s) →
      sprop H own sc p s = (.ok pv, s') → Spec sel (inner H own sc ks pv) (w.put s') (.throw e) w' →
      handler H fv = some (g, tr) → tr e w'.st = (.ok u, s2) → Spec sel (.call g [u, H.S.noop]) (w'.put s2) r w2 →
      Spec sel (.node own sc (.boundary p f ks)) w r w2
  -- svelte:head and title (svelte-head.server, svelte-head.title.server)
  | head {sel own sc ks w r w'} : Spec none (.frag own sc ks) w r w' →
      Spec sel (.node own sc (.head ks)) w (r.map Out.toHead) w'
  | title_throw {sel own sc ps w v s} : run H sc ps w.st = (.error (.js v), s) →
      Spec sel (.node own sc (.title ps)) w (.throw v) (w.put s)
  | title {sel own sc ps w t s} : run H sc ps w.st = (.ok t, s) →
      Spec sel (.node own sc (.title ps)) w (.ok { title := some t.toList }) (w.put s)

end SvelteSSR.Pkg00Front15
