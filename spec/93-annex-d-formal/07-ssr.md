---
id: sec-annex-d-ssr
title: Lean model of server rendering and hydration
---

The library `SvelteSSR` of the Lean project in `formal/lean` ([[ref:sec-annex-d-core]]) models server rendering and hydration ([[ref:sec-ssr-hydration]]) on top of the client model `SvelteRender` ([[ref:sec-annex-d-render]]). It renders the same core language (`SvelteRender.RNode`) with the same abstract operations on JavaScript values, so the server and the client of the model share one semantics of text runs, scopes, blocks, snippets, components, classes and styles. It defines:

- a DOM with namespaces (HTML, SVG and MathML), its HTML serialization, with the escaping of text and attribute values, void elements, raw text elements and comments, and a model of the HTML parser, precise enough to state what "parsing the server output as HTML" yields ([[ref:text.server.escape]], [[ref:ns.server-case]], [[ref:ssr.output.markers]]);
- server rendering of the core language, with hydration markers, the content of `svelte:head`, `{@html}`, `svelte:element`, `#await` blocks with thenables, and boundaries;
- hydration: claiming the server-rendered nodes in the body and in the head, repairing texts, attributes and blocks, and recovering from a hydration mismatch.

It proves that the server output of a fragment, without markers, is the DOM that `SvelteRender.render` gives for it, that parsing the server output gives that DOM back, that hydrating it adopts every node and leaves an instance that then behaves as a mounted one, and that the repairs of texts, attributes, `{@html}` and blocks do what [[ref:sec-hydration-repairs]] and the block clauses require. An executable, `svelte-model ssr` and `svelte-model hydrate`, runs the model, and a generator produces conformance tests from it. Like the rest of this annex, this clause is informative and adds no requirement.

## Files {#sec-annex-d-ssr-files}

| File | Content |
|---|---|
| `SvelteSSR/Basic.lean` | the DOM `DNode` with namespaces and raw HTML, the name tables (void, raw text, the admitted HTML, SVG and MathML names, the SVG tag names whose case the parser restores, the names that end foreign content), `normList`, `stripList` ([[ref:sec-annex-d-ssr-dom]]) |
| `SvelteSSR/Serialize.lean` | escaping and HTML serialization `serList` ([[ref:sec-annex-d-ssr-serialize]]) |
| `SvelteSSR/Parse.lean` | the tokenizer `run`, the tree construction `feed` and `parseHtml` ([[ref:sec-annex-d-ssr-parse]]) |
| `SvelteSSR/RoundTrip.lean` | serializable DOMs `wfList`, the round trip `parse_serialize` and escaping safety |
| `SvelteSSR/Server.lean` | the markers `Markers`, the server context `SCtx`, SerializeAttribute, server rendering `sRender`, `ssrTree` and `ssr`, the server output of a client instance `srvOf`, admissible fragments and `progAdmB` ([[ref:sec-annex-d-ssr-render]]) |
| `SvelteSSR/ServerProofs.lean` | `srvData_eq`, `sRender_mount`, `ssr_render`, `ssr_parse` and their lemmas |
| `SvelteSSR/Hydrate.lean` | claiming, repairs, the head and `hydrate` ([[ref:sec-annex-d-ssr-hydrate]]) |
| `SvelteSSR/HydrateProofs.lean` | `hydrate_ssr` and its lemmas |
| `SvelteSSR/Theorems.lean` | `ssr_hydrate`, `hydrate_update`, `hydrate_ssr_update`, the repair theorems ([[ref:sec-annex-d-ssr-theorems]]) |
| `SvelteSSR/Exe.lean` | the server context of the tiny oracle and `tinyS_lawful`, the model's markers and the subcommands `ssr` and `hydrate` ([[ref:sec-annex-d-ssr-executable]]) |
| `SvelteSSR/Examples.lean` | `#guard` checks of the executable model on small programs |
| `SvelteSSR/Axioms.lean` | the axiom audit: a `#guard_msgs` for each theorem |
| `tools/gen-lean-ssr-tests.js` | the test generator ([[ref:sec-annex-d-ssr-tests]]) |
| `tests/suite/90-formal-ssr/` | the generated tests |

Every definition cites, in its documentation comment, the clause ids and requirement ids it models. Helpers that model no requirement of their own (the states of the HTML tokenizer, the JSON conversions of the executable, the predicates used by the proofs) cite the clause of this annex they belong to, and the tokenizer and parser states also link to the HTML standard. `SvelteSSR` adds nothing to `SvelteCore` or `SvelteRender`; it uses `SvelteRender`'s core language, instances (`Inst`), abstract DOM (`Tree`), `mount`, `update`, `render` and their theorems.

## DOM {#sec-annex-d-ssr-dom}

A `DNode L` is a text node with its data, a comment with its data, an element with a namespace (`Ns`: HTML, SVG or MathML, [[ref:sec-namespaces]]), a local name, its attributes (a list of name and value), its listeners (of type `L`) and its children, or, in the server output only, the markup of an `{@html}` tag (`raw`), which the server writes verbatim ([[ref:html-tag.server]]). Strings are lists of code points. A DOM parsed from HTML has no listeners and no `raw` nodes.

`normList` removes the comments, the empty text nodes and the listeners: it is what remains of a DOM when the hydration markers are removed ([[ref:ssr.output.markers]]), and what an HTML serialization can express, since an empty text node has none. `stripList` removes the comments only: it is the DOM of a hydrated instance without its hydration markers ([[ref:sec-hydration-markers]]).

`domOf` turns an abstract DOM of `SvelteRender` (`Tree`) into DOM nodes: an element keeps its namespace, tag, attributes and listeners, its class tokens become a `class` attribute (the tokens separated by a space) and its style declarations a `style` attribute (`name: value`, with ` !important`, separated by `; `, omitted when there are none) ([[ref:attr.class.server]], [[ref:class.server]], [[ref:attr.style.server]], [[ref:style.server]]). The abstract DOM records tokens and declarations, not the Strings of these attributes, so the model writes them in this canonical form on the server and in the DOM it compares.

## Serialization {#sec-annex-d-ssr-serialize}

`serList` writes a list of nodes as HTML text:

- a text node as its data with `&` replaced by `&amp;`, `<` by `&lt;` ([[ref:text.server.escape]]) and U+000D by `&#13;`;
- a comment as `<!--`, its data and `-->`;
- a `raw` node as its markup, verbatim ([[ref:html-tag.server]]);
- an element as its start tag, its content and its end tag, with its local name, whose case is kept ([[ref:ns.server-case]]). Each attribute is written as a space, the name, `="`, the value with `&`, `"` and `<` replaced by `&amp;`, `&quot;` and `&lt;` (EscapeAttribute of [[ref:sec-serializeattribute]]) and U+000D by `&#13;`, and `"`. A void element of the HTML namespace has no content and no end tag ([[ref:markup.element.server]]); the content of a raw text element of the HTML namespace (`script`, `style`) is written verbatim ([[ref:markup.element.server-raw]]); a `pre` element whose content starts with a line feed gets one more line feed after its start tag, since the parser drops the first one ([[ref:markup.whitespace.pre-newline]]).

The escaping of U+000D and the extra line feed of `pre` go beyond what [[ref:sec-serializeattribute]] and [[ref:text.server.escape]] spell out; [[ref:sec-annex-d-ssr-findings]] explains why they are needed. For text they are an implementation-defined choice ([[ref:sec-text-server]]); for attribute values, `&#13;` differs from the text that SerializeAttribute writes, but parses to the value that the client sets.

## Parsing {#sec-annex-d-ssr-parse}

`parseHtml` is a model of the HTML parser of the HTML standard ([HTML, parsing](https://html.spec.whatwg.org/multipage/parsing.html)), applied to a `body` as the children of an element in the "in body" insertion mode:

1. input preprocessing: U+000D U+000A and a lone U+000D become U+000A;
2. a tokenizer that reads one code point at a time, with the states of the HTML tokenizer for data, tag open, end tag open, tag name, the attribute states (double-quoted, single-quoted and unquoted values, with duplicate attributes dropped), self-closing start tags, markup declarations, comments, bogus comments, character references, and the RAWTEXT content of `script` and `style` (switched to by the tree construction, from the name of an HTML element);
3. a tree construction with a stack of open elements and their namespaces. In HTML content, a start tag of a void element inserts an element (the void element names of [[ref:sec-void-elements]] other than `command`, which the HTML parser treats as an ordinary element), `svg` and `math` start an SVG and a MathML element, and another start tag pushes an HTML element. In foreign content, a start tag pushes an element of the current namespace, with the SVG tag names whose case the parser restores (`foreignObject`, `clipPath`, `linearGradient`, ...), except that the names that end foreign content (`b`, `div`, `p`, `span`, ...) close the foreign elements first; the content of `foreignObject` and of the MathML text integration points (`mi`, `mo`, `mn`, `ms`, `mtext`) is HTML content. An end tag closes up to the open element of that name if there is one and is ignored otherwise, characters are appended to the last text node, U+0000 is ignored, and a line feed right after a `pre` start tag is ignored; at the end, the open elements are closed.

The limits of the model are:

- only the character references `&amp;`, `&lt;`, `&gt;`, `&quot;` and `&#13;` are decoded; any other `&` is a literal `&`;
- the comment less-than sign states, the script data escape states, DOCTYPE, CDATA and processing instructions are not modelled, and a RAWTEXT end tag is recognized only when `>` follows the name directly;
- attribute names are lowercased in every namespace: the adjustment of SVG attribute names (`viewBox`, ...) and of foreign attributes (`xlink:href`, ...) is not modelled, nor are `mglyph`, `malignmark`, `annotation-xml` and the SVG HTML integration points `desc` and `title`;
- the tree construction is the generic behavior of "in body" and of foreign content. It coincides with the HTML standard only for well-nested input made of the admitted names. The admitted HTML names (`safeNames` and custom elements) leave out every element for which the standard closes or moves elements implicitly, ignores the tag, or changes the insertion mode: among others `p`, `li`, `dd`, `dt`, the headings, `a`, `button`, `form`, `nobr`, `col`, the table elements, `select`, `option`, `textarea` and `title`. The admitted SVG names (`svgNames`) and MathML names (`mathNames`) leave out the names that end foreign content and the integration points other than `foreignObject` and the MathML text integration points; the admitted attribute names of SVG and MathML elements are lowercase names that the parser does not adjust.

The round trip theorem holds for the **serializable** DOMs (`wfList`):

- no two adjacent text nodes, and no empty one;
- no U+0000 in texts and attribute values;
- comments without `-`, `>`, `<`, U+0000 and U+000D;
- elements with admitted names in their namespace and context (an HTML element directly in foreign content other than an integration point, or a foreign element whose name ends foreign content, is not serializable), valid and pairwise distinct attribute names admitted in the namespace, and no listeners;
- void elements without children;
- raw text elements whose content is at most one text that contains no `<`, U+0000 or U+000D;
- no `raw` nodes (the content of `{@html}` is arbitrary markup).

## Rendering {#sec-annex-d-ssr-render}

**JavaScript.** JavaScript is not formalized ([[ref:sec-annex-d-core-javascript]]). The server takes the operations of the client model (`SvelteRender.RCtx`), extended to `SCtx` with what only the server uses: IsThenable ([[ref:sec-isthenable]]), the Boolean value of a Boolean (for `translate`), the `transformError` option of `render`, and the function that does nothing passed to a `failed` snippet. Every definition and theorem takes the context as a parameter; it is never an axiom. `SCtx.Lawful` states three facts of ECMA-262 that the agreement of the server and the client attributes uses: ToString of a String is that String, and a String made from text is a String and is neither undefined nor null.

**Server context.** `SCtx.srv` is the client context in which an `#await` block sees a thenable as pending, whether or not it has settled, and any other value as its value ([[ref:await.server.pending]], [[ref:await.server.value]]). Server rendering and hydration both evaluate in it ([[ref:await.hydrate.pending]]).

**Server rendering.** `sRender P S M fuel sc ns` renders a fragment of the program `P` into DOM nodes with hydration markers. It follows the client rules of `SvelteRender` ([[ref:sec-ssr-construct-output]]), except where the server clauses differ:

- an element's attributes are evaluated with EvaluateAttributeValue and serialized with SerializeAttribute ([[ref:sec-serializeattribute]], [[ref:attr.server.serialize]], [[ref:attr.server.nullish]], [[ref:attr.server.boolean]], [[ref:attr.server.hidden]], [[ref:attr.server.translate]]) under its lowercased name in HTML, `class`, `style` and the `class:` and `style:` directives contribute as on the client, and event attributes are not evaluated ([[ref:event.server.omitted]]);
- an empty text run has no text node ([[ref:markup.expression-tag.server]]);
- the key expressions of `#key` and of keyed `#each` blocks are not evaluated ([[ref:key.server.no-evaluation]], [[ref:each.server.key]]);
- an `#await` block renders its pending fragment for a thenable and its then clause otherwise;
- `{@html}` writes the String of its value verbatim, between markers ([[ref:html-tag.server]]);
- a boundary whose content throws propagates the exception, unless `render` has a `transformError` function and the boundary a `failed` snippet, which is then rendered with the transformed error and the function that does nothing ([[ref:svelte-boundary.server.default-rethrow]], [[ref:svelte-boundary.server.failed]], [[ref:svelte-boundary.server.no-failed]]); a boundary that does not throw renders its content ([[ref:svelte-boundary.server.content]]);
- the special elements `svelte:window`, `svelte:document`, `svelte:body` and `svelte:head` are rendered as their pseudo-elements, as on the client.

`ssrTree` gives the `body` nodes, the root markers around the output without the special elements, and the `head` nodes, the content of the `svelte:head` elements in document order, each between head markers ([[ref:svelte-head.server]]). `ssr` serializes both ([[ref:sec-rendercomponent]]).

**The server output of an instance.** `srvOf M x` is the server output that corresponds to a client instance `x` of `SvelteRender` (`Inst`): the instance's elements with their server attributes (`dAttrs`), its texts (without the empty ones), and for each block its markers and the server output of its items. It is the bridge of the proofs: `sRender_mount` shows that the server renders `srvOf` of the instance that the client mounts in the server context.

**Admissible fragments.** `tadmList` holds for a fragment whose attributes the server writes as the client applies them, as `SvelteRender` models ApplyAttribute (`attrAdm`): every attribute has a name written in lowercase that is not a boolean attribute name, `hidden`, `translate`, `class` or `style`, and has a value (for an attribute without a value, step 6 of SerializeAttribute writes `true`, while the client sets the empty String, [[ref:attr.runtime.static]]), and is not one of the bound properties `bind:value` and `bind:checked`, which `SvelteRender` records as attributes and whose server output ([[ref:bind.server.value]], [[ref:bind.server.checked]]) is not modelled. `class`, `style`, directives and event attributes are admitted. `progAdm P` asks the same of the bodies of the program's snippets and components.

## Hydration markers {#sec-annex-d-ssr-markers}

The markers are a parameter `M : Markers`, since their text is implementation-defined ([[ref:sec-hydration-markers]]): an opening marker for each `Branch` (the root, the two branches of `#if`, the items and the else fragment of `#each`, `#key`, the three branches of `#await`, render tags, components, `svelte:element` without and with an element, a boundary showing its content or its `failed` snippet, `{@html}` and the head content), an item marker `sep` and an end marker `close`. A block with one item is written as its opening marker, its content, `sep` and `close` (`blk1`); the items of `#each` are each followed by `sep`; the root has no `sep` (`rootOut`). The theorems hold for every `M` that satisfies `Markers.OK`: every marker can be written in a comment, every opening marker is recognized as one by `isOpen`, different branches have different opening markers, and `close` and `sep` are not opening markers and differ.

The executable uses `modelMarkers` (`[`, `[if`, `[else`, `[each`, `[none`, `[key`, `[pending`, `[then`, `[catch`, `[render`, `[comp`, `[el0`, `[el1`, `[boundary`, `[failed`, `[html`, `[head`, `|` and `]`), for which `modelMarkers_ok` proves `Markers.OK`. They are not those of the reference implementation; the generated tests compare DOMs with comments removed.

## Hydration {#sec-annex-d-ssr-hydrate}

`hydrate P S M g fuel sc ns target head recover` follows [[ref:sec-hydrate]] and [[ref:sec-hydrateroot]]:

1. find the root marker among the children of the target (`findStart`). Without one, recover by mounting (`recover`, [[ref:api.hydrate.no-output]]) or fail with `hydration_failed` ([[ref:api.hydrate.no-output-no-recover]]);
2. instantiate the fragment as the client does (`SvelteRender.mount`) in the server context `S.srv`. An exception recovers or fails in the same way ([[ref:api.hydrate.user-exception]], [[ref:api.hydrate.user-exception-no-recover]]);
3. claim the nodes after the root marker in document order, following the instance (`claimList`), then expect the end marker; any other node there is a hydration mismatch ([[ref:hydrate.mismatch.trailing]]);
4. claim the head content in `head` (`claimHeads`). A difference inside a head block is a hydration mismatch, handled as in step 3.

Claiming an instance:

- A **text** claims a text node and sets its data when it differs ([[ref:hydrate.text.repair]]). When the next node is not a text, it creates a text node with the client value, without a mismatch: the server writes no text node for an empty run.
- An **element** claims an element, claims all its children, and keeps the element name of the server: the static parts of the template are not compared ([[ref:sec-hydration-repairs]]). It then applies `repairAttrs` to the attributes that the client computes (`dAttrs`): each attribute that the client renders is set when its server value differs or is missing, except `src`, `srcset` and the `href` of `link`, which keep their server state ([[ref:attr.runtime.hydration-src]]); an attribute that the client does not render is removed ([[ref:hydrate.attribute.repair]]). The element receives the client listeners ([[ref:api.hydrate.interactive]]).
- A **special element** claims nothing in the body. The content of each `svelte:head` claims, in the head, the first head block after the previously claimed one, whatever nodes come before it (`findHead`), such as the page's own `meta` elements ([[ref:svelte-head.hydrate]]). When the head has no such block, the content is created after the nodes of the head, without a mismatch ([[ref:svelte-head.hydrate.missing]]).
- An **`{@html}` tag** keeps the server-rendered nodes up to its end marker, whatever their content ([[ref:hydrate.html.kept]]). It does so also when the client value is empty, a case that the specification leaves implementation-defined ([[ref:sec-annex-d-ssr-simplifications]]).
- A **block** claims its content when the server opened it with the marker of the client's branch. When the server opened it with another opening marker (another branch of `#if` or `#await`, items where the client has the else fragment or the reverse, `svelte:element` with and without an element), it removes the server content up to the matching end marker and creates the client's ([[ref:if.hydrate.mismatch]], [[ref:each.hydrate.mismatch]], [[ref:await.hydrate.mismatch]]). An `#each` block claims the items that both rendered, then creates the client's remaining items or removes the server's remaining ones ([[ref:each.hydrate.count]]). A comment that is not an opening marker is a mismatch.
- Any other difference, such as an element where a text or a block is expected, or a missing node, is a **hydration mismatch** ([[ref:sec-hydration-mismatch]]). `hydrate` then emits `hydration_mismatch` ([[ref:hydrate.mismatch.warning]]) and either mounts again ([[ref:api.hydrate.mismatch-recover]]) or fails ([[ref:api.hydrate.mismatch-no-recover]]).

The outcome is `hydrated` with the instance, the hydrated children of the target and of the head (the nodes that the head keeps, then the created head content) and a log of the actions taken (claim, set text, set attribute, remove attribute, create text, create block, remove), `recovered` with the instance mounted again and the warnings, or `failed`. `HAction.adopting` holds for a claim and for the creation of an empty text.

## Theorems {#sec-annex-d-ssr-theorems}

Every theorem is checked by the kernel and listed in `SvelteSSR/Axioms.lean`; none depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, and `lake env leanchecker --fresh SvelteSSR` replays the library. The theorems hold for every program `P`, server context `S` with `S.Lawful`, admissible program (`progAdm P`) and markers `M` with `M.OK`. Their hypotheses can hold together: `tinyS_lawful` proves `S.Lawful` for the oracle of the executable, `modelMarkers_ok` proves `M.OK` for its markers, `progAdmB_sound` reduces `progAdm` to a check, and the `#guard`s of `SvelteSSR/Examples.lean` evaluate `tadmList`, `progAdmB`, `Inst.healthyL`, `Inst.tsepL` and `wfList` on the example program in four scopes, where all of them hold. The executable reports these hypotheses for each generated program ([[ref:sec-annex-d-ssr-tests]]); they do not hold for every one of them.

**Round trip.** Parsing the serialization of a serializable DOM gives back that DOM, with its namespaces ([[ref:sec-annex-d-ssr-parse]]):

```lean
theorem parse_serialize {L : Type} (ns : List (DNode L)) (h : wfList .html ns = true) :
    parseHtml (serList ns) = ns
```

**Escaping safety.** The escaped form of any text is read as character tokens only, so a value cannot start a tag, a comment or a character reference ([[ref:text.server.escape]]); and a start tag with any attribute values (without U+0000) is read as exactly one start tag with exactly those attributes ([[ref:attr.server.escape]]):

```lean
theorem tokens_escText (d : Str) : run .data (escText d) = d.map .char

theorem tokens_startTag (n : Str) (as : List (Str × Str)) (hn : nameOK n = true)
    (ha : attrsOK as = true) (hr : isRaw n = false) :
    run .data ('<' :: n ++ serAttrs as ++ ['>']) = [.startTag n as false]
```

**Attributes.** For admissible attributes, the state of an element in the server output is the state that the client computes, without its listeners ([[ref:attr.server.serialize]], [[ref:class.server]], [[ref:style.server]], [[ref:event.server.omitted]]):

```lean
theorem srvData_eq (ns : Ns) (tag : String) (spread : Bool) (sc : Scope V) {as : List RAttr}
    {d : EData V} (hadm : as.all attrAdm = true) (h : attrsOf S.srv spread sc as = .ok d) :
    srvData S ns tag spread sc as = .ok { d with listeners := [] }
```

**Server output is `render`.** When the client instantiates an admissible fragment in the server context without a boundary showing its `failed` snippet (`Inst.healthyL`), server rendering succeeds; its body nodes are the root markers around `srvOfL` of the instance without the special elements, its head nodes the content of `svelte:head`; and, without markers, empty texts and listeners, they are the DOM that `SvelteRender.render` gives: the forest without its special elements (`Tree.stripL`) and the content of `svelte:head` (`headL`) ([[ref:ssr.output.body]], [[ref:svelte-head.server]]):

```lean
theorem ssr_render (g n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)) (h : mount P S.srv g n p sc ns = .ok is) (hadm : tadmList ns = true)
    (hh : Inst.healthyL is = true) :
    ∃ ts, render P S.srv n sc ns = .ok ts ∧
      ssrTree (L := L) P S M n sc ns =
        .ok (rootOut M .root (dStripL (srvOfL M is)), dHeadL M (srvOfL M is)) ∧
      (normList (rootOut M .root (dStripL (srvOfL M is : List (DNode L)))) : List (DNode L')) =
        normList (domOfL (Tree.stripL ts)) ∧
      (normList (dHeadL M (srvOfL M is : List (DNode L))) : List (DNode L')) =
        normList (domOfL (headL ts))
```

**Parsing the server output.** When, in addition, the body nodes are serializable, the parser gives them back from the body HTML, so, without markers and empty texts, the DOM that `render` gives ([[ref:ssr.output.markers]], [[ref:ns.server-case]]):

```lean
theorem ssr_parse (g n : Nat) (p : List Nat) (sc : Scope V) (ns : List RNode)
    (is : List (Inst V)) (h : mount P S.srv g n p sc ns = .ok is) (hadm : tadmList ns = true)
    (hh : Inst.healthyL is = true)
    (hwf : wfList .html (rootOut M .root (dStripL (srvOfL M is : List (DNode Unit)))) = true) :
    ∃ body head ts, ssr P S M n sc ns = .ok (body, head) ∧ render P S.srv n sc ns = .ok ts ∧
      parseHtml body = rootOut M .root (dStripL (srvOfL M is : List (DNode Unit))) ∧
      (normList (parseHtml body : List (DNode Unit)) : List (DNode Unit)) =
        normList (domOfL (Tree.stripL ts))
```

**Hydration adopts the server output.** When the target contains, between nodes without a root marker before it and any nodes after it, the body nodes of the server output of an instance, and the head contains the head nodes, between nodes without a head marker before them and any nodes after them, `hydrate` succeeds with that instance; every action adopts a node; and without markers the target is the surrounding nodes around the client's DOM, and the head the surrounding head nodes around the content of `svelte:head`, once ([[ref:api.hydrate.adopt]], [[ref:api.hydrate.surrounding]], [[ref:svelte-head.hydrate]]). `Inst.tsepL M is` says that no empty text run of the instance is followed by a text node of the server output of its next siblings: the server writes nothing for the empty run, so its text node is created, and the next server text must not be taken for it.

```lean
theorem hydrate_ssr (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none) :
    ∃ body head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root (dStripL (srvOfL M is)) ++ after)
        (headBefore ++ dHeadL M (srvOfL M is) ++ headAfter) recover = .hydrated is body head log ∧
      stripList body = stripList before ++ dStripL (domOfL (Inst.viewL is)) ++ stripList after ∧
      stripList head = stripList headBefore ++ domOfL (headL (Inst.viewL is)) ++ stripList headAfter ∧
      log.all HAction.adopting = true
```

**Server rendering followed by hydration.** The two combine: server rendering, serialization, parsing and hydration give the client's DOM of `render` in the server context, with its listeners, by adopting every node. The head is passed as nodes: its HTML is not parsed back ([[ref:sec-annex-d-ssr-not-proved]]).

```lean
theorem ssr_hydrate (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hadm : tadmList ns = true)
    (hh : Inst.healthyL is = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL (srvOfL M is : List (DNode (Lis V))))) = true) :
    ∃ bodyNodes headNodes ts, ssrTree P S M n sc ns = .ok (bodyNodes, headNodes) ∧
      render P S.srv n sc ns = .ok ts ∧
      ∃ body head log,
        hydrate P S M g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        stripList body = stripList before ++ domOfL (Tree.stripL ts) ++ stripList after ∧
        stripList head = stripList headBefore ++ domOfL (headL ts) ++ stripList headAfter ∧
        log.all HAction.adopting = true
```

**After hydration.** A successful `hydrate` has the instance that `mount` creates (`hydrate_mount`), so every later update of that instance, in any context and any scope, has the view of `render`, by `SvelteRender.update_view`. This is a statement about the instance, not about the hydrated DOM `b`, which does not appear in it: the model has no DOM updates ([[ref:sec-annex-d-ssr-not-proved]]).

```lean
theorem hydrate_update (P : Prog) (S : SCtx V) (M : Markers) (g fuel : Nat) (sc : Scope V)
    (ns : List RNode) (target head : List (DNode (Lis V))) (recover : Bool) {is : List (Inst V)}
    {b h : List (DNode (Lis V))} {log : List HAction}
    (hy : hydrate P S M g fuel sc ns target head recover = .hydrated is b h log)
    (hh : Inst.healthyL is = true) (C : RCtx V) (g' : Nat) (sc' : Scope V) :
    (update P C g' fuel [] sc' ns is).map Inst.viewL = render P C fuel sc' ns
```

`hydrate_ssr_update` connects the two in the situation of `hydrate_ssr`: the hydrated target, without markers and surrounding nodes, is the DOM of the view of the instance, and every update of that instance has the view of `render`; so the updates start from the DOM that the instance describes ([[ref:api.hydrate.interactive]]):

```lean
theorem hydrate_ssr_update (P : Prog) (S : SCtx V) (M : Markers) (hM : M.OK) (g n : Nat)
    (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (before after headBefore headAfter : List (DNode (Lis V))) (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hh : Inst.healthyL is = true)
    (ht : Inst.tsepL M is = true) (hb : findStart M before = none)
    (hhb : findHead M headBefore = none) :
    ∃ body head log,
      hydrate P S M g n sc ns (before ++ rootOut M .root (dStripL (srvOfL M is)) ++ after)
        (headBefore ++ dHeadL M (srvOfL M is) ++ headAfter) recover = .hydrated is body head log ∧
      stripList body = stripList before ++ dStripL (domOfL (Inst.viewL is)) ++ stripList after ∧
      ∀ (C : RCtx V) (g' : Nat) (sc' : Scope V),
        (update P C g' n [] sc' ns is).map Inst.viewL = render P C n sc' ns
```

**Repairs.** These hold for any server-rendered nodes, not only the model's own output:

- `hydrate_text_repair`: a text claims the server's text node and sets its data when it differs ([[ref:hydrate.text.repair]]):

  ```lean
  theorem hydrate_text_repair (M : Markers) (id : NodeId) (s : String) (t : Str)
      (rest : List (DNode (Lis V))) :
      claimNode M (.text id s : Inst V) (.text t :: rest) =
        .ok ([.text s.toList], rest, if t = s.toList then [.claim] else [.claim, .setText])
  ```

- `repairAttrs_set`, `repairAttrs_remove`, `repairAttrs_keep`: after `repairAttrs`, a claimed element has every attribute that the client renders with the client value, and no attribute that the client does not render, except the attributes of [[ref:attr.runtime.hydration-src]], which keep their server value ([[ref:hydrate.attribute.repair]]):

  ```lean
  theorem repairAttrs_set (el : Str) (sv cl : List (Str × Str)) {k v : Str} (h : (k, v) ∈ cl)
      (hn : (cl.map Prod.fst).Nodup) (hk : keepsServerValue el k = false) :
      (k, v) ∈ (repairAttrs el sv cl).1

  theorem repairAttrs_remove (el : Str) (sv cl : List (Str × Str)) {k w : Str}
      (hc : ∀ v, (k, v) ∉ cl) (hk : keepsServerValue el k = false) :
      (k, w) ∉ (repairAttrs el sv cl).1

  theorem repairAttrs_keep (el : Str) (sv cl : List (Str × Str)) {k w : Str} (h : (k, w) ∈ sv)
      (hk : keepsServerValue el k = true) : (k, w) ∈ (repairAttrs el sv cl).1
  ```

- `hydrate_if_mismatch`, `hydrate_await_mismatch`, `hydrate_each_mismatch_items`, `hydrate_each_mismatch_else`: a block whose server output is that of another branch (of `#if`, of `#await`, items where the client has the else fragment, or the reverse) ends up, without markers, as the client's content, and the claim continues after the server's block ([[ref:if.hydrate.mismatch]], [[ref:await.hydrate.mismatch]], [[ref:each.hydrate.mismatch]]). For example:

  ```lean
  theorem hydrate_if_mismatch (t : Bool) (c c' : List (Inst V)) (rest : List (DNode (Lis V))) :
      ∃ out log, claimNode M (.ifb t c) (dStripL (srvOf M (.ifb (!t) c')) ++ rest) = .ok (out, rest, log) ∧
        stripList out = dStripL (domOfL (Inst.viewL c))
  ```

- `hydrate_each_fewer` and `hydrate_each_more`: an `#each` block whose client items are the server's followed by more items, or the server's without its last ones, claims the common items and creates or removes the others ([[ref:each.hydrate.count]]):

  ```lean
  theorem hydrate_each_fewer (xs ys : List (Inst V)) (hy : ys ≠ []) (he : Inst.eokL xs = true)
      (ht : Inst.tsepI M xs = true) (rest : List (DNode (Lis V))) :
      ∃ out log, claimNode M (.each (xs ++ ys) false []) (dStripL (srvOf M (.each xs false [])) ++ rest) =
        .ok (out, rest, log) ∧ stripList out = dStripL (domOfL (Inst.viewL (xs ++ ys)))
  ```

- `hydrate_html_kept`: an `{@html}` tag whose client String is not empty claims the server's nodes and does not apply the client value ([[ref:hydrate.html.kept]], [[ref:html-tag.hydrate.mismatch]]). The proof does not use the hypothesis `_hs`; it restricts the statement to what the specification requires:

  ```lean
  theorem hydrate_html_kept (id id' : NodeId) (v v' : V) (s s' : String) (_hs : s ≠ "")
      (rest : List (DNode (Lis V))) :
      claimNode M (.raw id v s) (dStripL (srvOf M (.raw id' v' s')) ++ rest) =
        .ok (dStripL (srvOf M (.raw id' v' s')), rest, [.claim])
  ```

- `claimHeads_missing`: when the head has no head block, the content of each `svelte:head` is created once, after the nodes of the head, in order, without a mismatch ([[ref:svelte-head.hydrate.missing]]):

  ```lean
  theorem claimHeads_missing (M : Markers) (hs : List (DNode (Lis V))) (hn : findHead M hs = none) :
      ∀ (cs : List (List (Inst V))),
        claimHeads M cs hs = .ok (hs, cs.flatMap (fun c => blk1 M .head (freshOf c)),
          cs.map (fun _ => .createBlock))
  ```

The other theorems are lemmas: the tokenizer and tree construction lemmas of `RoundTrip.lean`; the agreement of SerializeAttribute and ApplyAttribute step by step (`srvStep_agree`, `fold_agree`); `sRender_mount`, by mutual induction with `mount`; the commutation of markers, special elements and normalization (`srvOf_norm`, `strip_dom1`, `head_dom`, ...); `mount_eok` (an `#each` instance has items or its fallback, not both); the claiming induction `claimNode_srv`, `claimList_srv`, `claimItems_srv`; the head lemmas (`heads_srv`, `findHead_append`, `claimHeads_srv`); `lookup_mem` for `progAdmB_sound`; and `Bal`, which says that `skipBlock` passes over the server output of any instance at any depth (`bal_srv`).

### Not proved {#sec-annex-d-ssr-not-proved}

- **Agreement with the HTML standard.** That `parseHtml` agrees with the HTML parser on serializable DOMs is not proved: the parser is a model ([[ref:sec-annex-d-ssr-parse]]), checked by the generated tests, which parse the reference output with the parser of the test environment.
- **The hypotheses on the output.** That the server output of an admissible fragment is serializable (`hwf`) and that its empty runs are separated (`ht`) is not proved for all fragments; neither holds for all of them. `hwf` fails for any non-empty `{@html}` content (`wfNode` of a `raw` node is false), for an element outside the admitted names (`p`, `ul`, `li`, ...), and for an HTML element written directly in an SVG element; `ht` fails for a static text after an empty run. The executable reports both for each step (`hyps`), and each generated test says in a comment whether the hypotheses of `ssr_parse` and `hydrate_ssr` hold for its program. For a program outside them, the generator still checks the conclusions computed by the executable (the parsed body is the DOM of `render`, and hydration adopts every node) and leaves the program out when they fail. Of the 96 tests of seed 1, 74 are within the hypotheses of `ssr_parse` and `ssr_hydrate` and all 96 within those of `hydrate_ssr`; the other 22 use `{@html}` or the names `p`, `ul` and `li`.
- **The head HTML.** `ssr_hydrate` passes the head nodes of the server output to `hydrate`, not the head HTML parsed again, and `ssr_parse` says nothing about the head HTML. The head content (`title`, `meta`) is also outside the parser model: `title` is an RCDATA element and is not an admitted name. The generated tests parse the head HTML with the parser of the test environment.
- **Updates of the hydrated DOM.** The model has no DOM updates: `hydrate_update` is about the view of the instance. After a repair that keeps a server value (`{@html}`, `src`, `srcset`, the `href` of `link`) the hydrated DOM differs from the view of the instance, and what an update with an unchanged value does to that DOM ([[ref:hydrate.html.update]]) is not modelled in these files. Only for the model's own output with the same scope (`hydrate_ssr_update`) is the hydrated DOM the view. [[ref:sec-annex-d-ssr-full-update]] models the hydrated DOM after updates for `{@html}` and attributes.
- **Failed boundaries.** The theorems assume that no boundary shows its `failed` snippet (`Inst.healthyL`). The server renders `failed` snippets, but their hydration is not proved, and the executable has no `transformError`.
- **Hydration of other HTML.** For a server output that differs from the model's own, only the repair theorems above are proved; they cover one block or one attribute list at a time. That `hydrate` of the server output of one scope, with another scope, gives the client DOM is not proved, and is not true in general: it keeps the element names of the server (also for a `svelte:element` whose tag changed, [[ref:sec-annex-d-ssr-findings]]), `{@html}` content and the server state of `src`, `srcset` and the `href` of `link`, as the specification allows or requires. For `#each`, only the prefix cases (the client's items extend the server's, or the reverse) are proved; reordered keyed items are re-rendered by the model and not covered by a theorem. The generator checks the hydration of the server output of step 0 with the values of step 1 against the reference ([[ref:sec-annex-d-ssr-tests]]).
- **Agreement with the abstract syntax.** That the lowering of `SvelteCore.Node` to the core language agrees with the static steps of the specification is not proved ([[ref:sec-annex-d-render-not-proved]]).

## The full model {#sec-annex-d-ssr-full}

The files `Full*.lean` extend the model to what the theorems above leave out: attributes outside the admissible subset, updates of the hydrated DOM, the algorithms of the imperative API, hydratable values, asynchronous server rendering, the head of the result, custom elements on the server and the observable markers. They import the files above and change none of their definitions. `AxiomsFull.lean` lists every theorem of these files in a `#guard_msgs` audit; they depend on `propext`, `Classical.choice` and `Quot.sound` only.

| File | Content |
|---|---|
| `SvelteSSR/FullAttrs.lean` | the relations `ARel` and `ARel3`, the shape of any server output (`sRender_shape`), `hydrate_ssr_all` and `ssr_hydrate_all` ([[ref:sec-annex-d-ssr-full-attrs]]) |
| `SvelteSSR/FullUpdate.lean` | the state that hydration leaves and the DOM after updates: `stOf`, `realize`, `patchAttrs`, the attribute and `{@html}` theorems ([[ref:sec-annex-d-ssr-full-update]]) |
| `SvelteSSR/FullApi.lean` | RenderComponent, `render`, `hydrate`, `mount` and `unmount` as algorithms, and `hydrate_is_api` ([[ref:sec-annex-d-ssr-full-api]]) |
| `SvelteSSR/FullHydratable.lean` | `hydratable` on the server and the client, the script of the head, and its place in RenderComponent ([[ref:sec-annex-d-ssr-full-hydratable]]) |
| `SvelteSSR/FullAsync.lean` | the order of asynchronous output and the awaited server context ([[ref:sec-annex-d-ssr-full-async]]) |
| `SvelteSSR/FullHead.lean` | the head of the result, custom elements and the observable markers ([[ref:sec-annex-d-ssr-full-head]]) |
| `SvelteSSR/FullExe.lean` | the subcommands `ssr-head` and `ssr-all` |
| `SvelteSSR/AxiomsFull.lean` | the axiom audit of these files |
| `tools/gen-lean-ssr-full-tests.js` | the test generator ([[ref:sec-annex-d-ssr-full-tests]]) |
| `tests/suite/90-formal-ssr-full/` | the generated tests |

### All attributes {#sec-annex-d-ssr-full-attrs}

`ARel R a b` relates two DOMs of the same shape whose element attributes are related by `R`. `sRender_shape` proves, by mutual induction with `mount`, that the server output of any fragment, whatever its attributes, has the shape of `srvOf` of the instance that the client mounts in the server context, as long as no boundary shows its `failed` snippet (`noFailedL`, which the theorem needs because a `failed` snippet's markers differ from the instance's). The claiming functions are then proved to accept any attribute list of the server (`claimNode_all`, `claimList_all`): they only repair attributes ([[ref:hydrate.attribute.repair]]).

`ARel3 R x s y` relates three DOMs of the same shape: the hydrated DOM, the target before hydration and the client's DOM, where `created` allows an empty text that hydration creates and the server did not write. With `RepairedFrom n s a b` (`a` is `(repairAttrs n s b).1`), it says of each hydrated element that its attributes are those that `repairAttrs` gives from the attributes `s` of the corresponding element of the target, which is the parsed server output, and the client's attributes `b`.

```lean
theorem ssr_hydrate_all (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (out : List (DNode (Lis V))) (before after headBefore headAfter : List (DNode (Lis V)))
    (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hs : sRender P S M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) :
    ∃ bodyNodes headNodes ts, ssrTree P S M n sc ns = .ok (bodyNodes, headNodes) ∧
      render P S.srv n sc ns = .ok ts ∧
      ∃ body head log,
        hydrate P S M g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ARel3 RepairedFrom (stripList body) (stripList (before ++ parseHtml (serList bodyNodes) ++ after))
          (stripList before ++ domOfL (Tree.stripL ts) ++ stripList after) ∧
        ARel3 RepairedFrom (stripList head) (stripList (headBefore ++ headNodes ++ headAfter))
          (stripList headBefore ++ domOfL (headL ts) ++ stripList headAfter) ∧
        log.all HAction.adoptingOrAttr = true
```

It has no admissibility hypothesis: for every attribute, hydrating the parsed server output keeps every node, and each element's attributes are the client's after `repairAttrs` of the server's, which keeps the server value only where [[ref:sec-hydration-repairs]] allows it. `hwf` is now on the server output, not on the client's DOM. SerializeAttribute itself is characterized by `serializeAttr_nullish`, `serializeAttr_boolean_present`, `serializeAttr_boolean_absent`, `serializeAttr_hidden_until_found`, `serializeAttr_hidden_boolean`, `serializeAttr_translate_true` and `serializeAttr_translate_false` ([[ref:attr.server.nullish]], [[ref:attr.server.boolean]], [[ref:attr.server.hidden]], [[ref:attr.server.translate]]), and `srvStep_name` gives the lowercased name in HTML ([[ref:attr.server.serialize]]). `hydrate_ssr_kids` exposes the hydrated nodes between the root markers, for the next clause.

### Updates of the hydrated DOM {#sec-annex-d-ssr-full-update}

A hydration state `HState` records, by node identity, the hydrated nodes of each `{@html}` tag and, for each element, its attributes in the DOM and the attributes that the client rendered when it was hydrated. `realize st x` is the DOM of an instance in that state: kept `{@html}` nodes are reused by identity, the attributes of a kept element are patched by `patchAttrs dom old new` (an attribute whose client value changed is set or removed, any other keeps its DOM value, [[ref:attr.runtime.update]]), and everything else is the client's DOM.

The state is built from the output of `hydrate`, not given: `stOf` reads it off the hydrated nodes, and `realize_stOf` proves, by mutual induction over the instance, that `realize` of that state is the hydrated DOM. `hydrate_state` and `ssr_hydrate_state` put this together with `hydrate_ssr_kids`; they need one hypothesis more than `ssr_hydrate_all`, that the node identities of the instance are distinct (`hn`, which `svelte-model ssr-all` reports as `idsNodup`):

```lean
theorem ssr_hydrate_state (g n : Nat) (sc : Scope V) (ns : List RNode) (is : List (Inst V))
    (out : List (DNode (Lis V))) (before after headBefore headAfter : List (DNode (Lis V)))
    (recover : Bool)
    (h : mount P S.srv g n [] sc ns = .ok is) (hs : sRender P S M n sc ns = .ok out)
    (hh : Inst.healthyL is = true) (hf : noFailedL M out = true) (ht : Inst.tsepL M is = true)
    (hb : findStart M before = none) (hhb : findHead M headBefore = none)
    (hwf : wfList .html (rootOut M .root (dStripL out)) = true) (hn : (Inst.idsL is).Nodup) :
    ∃ bodyNodes headNodes, ssrTree P S M n sc ns = .ok (bodyNodes, headNodes) ∧
      ∃ body head log,
        hydrate P S M g n sc ns (before ++ parseHtml (serList bodyNodes) ++ after)
          (headBefore ++ headNodes ++ headAfter) recover = .hydrated is body head log ∧
        ∃ st, stripList body = stripList before ++ realizeL st is ++ stripList after ∧
          StOK is (stripList (parseHtml (serList bodyNodes) : List (DNode (Lis V)))) st
```

`StOK` says that every attribute entry of the state is an element of the instance with the client attributes it had, and DOM attributes repaired from those of an element of the same name in the parsed server output. For the value of one attribute, `repairAttrs_lookup` and `hydrated_attr_value` prove, when names occur once:

```lean
theorem hydrated_attr_value (el : Str) (sv cl cl' : List (Str × Str)) (k : Str)
    (hs : (sv.map Prod.fst).Nodup) (hc : (cl.map Prod.fst).Nodup) :
    attrLookup k (patchAttrs (repairAttrs el sv cl).1 cl cl') =
      if keepsServerValue el k = true ∧ attrLookup k cl' = attrLookup k cl then attrLookup k sv
      else attrLookup k cl'
```

so after hydration and the next update, every attribute has the client's new value, except `src`, `srcset` and the `href` of `link` while their client value has not changed, which keep the server's ([[ref:hydrate.attribute.repair]], [[ref:attr.runtime.hydration-src]], [[ref:attr.runtime.update]]). `hydrated_update_attr` states this for an element that an update keeps, in a state that satisfies `StOK`. For `{@html}`, `uNode_html_keep` shows that `update` keeps the identity of the node when the value is strictly equal, so `html_update_keeps` gives the kept server content and `html_update_replaces` the new content when the value changed ([[ref:hydrate.html.update]], [[ref:hydrate.html.kept]]); both hold for every state, in particular the one of `hydrate_state`. Without kept values the state is `HState.clean`, `realize_clean` gives the view, and `update_realize_clean` connects it to `SvelteRender.update`: the DOM after an update is that of `render` in the new scope.

### The imperative API {#sec-annex-d-ssr-full-api}

`renderComponent` follows RenderComponent ([[ref:sec-rendercomponent]]) with the rendering of the root instance as a parameter (`Component`: the completion of the render in a mode, whether it started asynchronous work outside a boundary with a `pending` snippet, and the outcomes of the `onDestroy` callbacks) and SerializeHydratables as a parameter (`Hydr`). `completion` follows steps 5 to 7: in sync mode, asynchronous work started by step 5 makes the completion `await_invalid` whether or not the render threw (`render_sync_await_invalid`), and in async mode an exception of SerializeHydratables replaces a normal completion (`render_serialize_failed`). `renderApi` checks the options first. The other theorems are `render_csp_invalid` and `render_id_prefix_invalid` (the option errors), `render_sync_mode_await`, `render_throw`, `render_ondestroy_throw`, `render_events` and `destroyEvents_abort_last` (exceptions and the destroy events), `render_output` (the head is the hydratable script, the head content, the title and the styles, in this order), `render_head_empty`, `render_hashes_empty` and `render_hashes_script` ([[ref:api.render.hashes]], [[ref:api.render.csp-invalid]]). The `html` property is `ResultObj.html`, the `body` by definition ([[ref:api.render.html-alias]]).

`hydrateApi` follows `hydrate` ([[ref:sec-hydrate]]) over an abstract outcome of claiming the root (`HRoot`), with `hydrate_no_output`, `hydrate_no_output_no_recover`, `hydrate_mismatch_recover`, `hydrate_mismatch_no_recover`, `hydrate_user_exception`, `hydrate_user_exception_no_recover`, `hydrate_svelte_error`, `hydrate_recover_intro` and `hydrate_returns`; several of them hold by the definition of `hydrateApi`, which transcribes the steps. `hydrate_is_api` proves that the model's `hydrate` of the core language is an instance of it, for every `intro` option:

```lean
theorem hydrate_is_api {V : Type} (P : Prog) (S : SCtx V) (M : Markers) (g fuel : Nat)
    (sc : Scope V) (ns : List RNode) (target head : List (DNode (Lis V))) (recover : Bool)
    (intro : Option Bool) :
    toApi (hydrate P S M g fuel sc ns target head recover) (some (intro.getD false)) =
      hydrateApi (some recover) intro (findStart M target).isSome
        (match findStart M target with
         | some (_, after) => coreRoot P S M g fuel sc ns after head
         | none => .mismatch)
        (coreMount P S g fuel sc ns)
```

The core language has no transitions, so `SvelteSSR.hydrate` does not take `intro`; `toApi` records the `intro` of the recovery, and that it is the option of `hydrate` comes from `hydrate_recover_intro`.

`mountApi`, `unmountApi` and `recoverDoc` model the children of the target as a list of nodes owned by root instances, and the global listeners (`svelte:window`, `svelte:document`, `svelte:body`) with their owners. When the instantiation throws after creating nodes and adding listeners, `mount` removes them: `mount_throw` proves that the target and the listeners are those before the call ([[ref:api.mount.throw]], [[ref:api.mount.throw-cleanup]]). `recoverDoc` is steps 8 and 9 of `hydrate` on the document: `recover_target` proves that the target then holds only the mounted instance (the server output and the nodes around it are removed, [[ref:api.hydrate.mismatch-recover]]), and `recover_cleanup` that the listeners of the instance are those of the mount, those of the failed attempt being removed ([[ref:api.hydrate.recover-cleanup]]). `unmount_independent`, `mount_unmount` and `unmount_hydrated` cover [[ref:api.mount.multiple]] and [[ref:api.unmount.hydrated]].

### Hydratable values {#sec-annex-d-ssr-full-hydratable}

Serialization (devalue in the reference) and the execution of the `script` element (ECMAScript) are external, so they are a parameter `Ser`: `ser`, `deser`, `enc` (the text of a classic script for the entries), `run` (what executing a script text makes available to `hydratable` on the client) and `promises` (the promises that a value contains, with how they settle). `Ser.Lawful` states the laws the model relies on: a deserialized copy serializes as the original (`ser_deser`, "equal serializations reconstruct equal values" of [[ref:sec-hydratable-serialize]]); executing the text that the model writes makes exactly the encoded entries available (`run_enc`, which includes the assumption that `escLt` preserves the meaning of the text, true when `enc` writes `<` only inside string literals); and that text has no U+0000 or U+000D and is not empty.

On the server, `hydratableSrv` keeps the first value of a key (`srv_first`, `srv_same_key`), reports clobbering in development mode (`srv_clobbering`), throws there when *fn* of a later call throws or returns a value that is not serializable (`srv_same_key_throws`, [[ref:api.hydratable.server.same-key-throws]]), needs a render (`srv_context`), throws on a value that cannot be serialized (`srv_unserializable`), keeps the serialization of each value in its entry (`srv_tableOK`), and each render has its own table (`srv_isolation`). `serializeHydratables` follows [[ref:sec-serializehydratables]]: an empty table gives no script and no warning (`serialize_empty`, step 1); otherwise the promises are those of the values of the table (`promisesOf`), each one that had not settled gives `unresolved_hydratable` (`serialize_unresolved`), a rejected or unserializable one fails (`serialize_failed`), and otherwise the script is written (`serialize_script`). `escLt` writes `<` as the escape `<`, so the text contains no `<` (`script_no_lt`) and no `</script` or `<!--` (`script_no_end`), and `script_parse` proves that parsing the serialized script element gives it back ([[ref:api.hydratable.server.escape]]); `script_nonce` covers the nonce.

`hydrOf` is SerializeHydratables as the parameter of RenderComponent: `render_hydratable_rejected` proves that a rejected promise fails the awaited render with `hydratable_serialization_failed` ([[ref:api.hydratable.server.rejected]], [[ref:api.hydratable.server.unserializable-promise]]), `render_hydratable_script` that the head of a successful awaited render starts with the script, and `render_hydratable_none` that an empty table adds no script and no hash ([[ref:api.hydratable.server.script]]). On the client, `transfer` follows a value from the server's table to the hydrating client: the serialized script is parsed, its text executed, and `hydratable` with a key of the table returns, without calling `fn`, a value that serializes as the server's value of that key ([[ref:api.hydratable.client.transferred]]). `cli_transferred`, `cli_not_hydrating`, `cli_missing_dev` and `cli_missing_prod` cover the cases of [[ref:sec-hydratable-client]].

### Asynchronous server rendering {#sec-annex-d-ssr-full-async}

A template is a list of slots: static text, an `await` expression, or a boundary with a `pending` snippet. `asyncRender` starts every expression and writes each value at its slot when it settles. `fillAll_perm` and `asyncRender_resolved` prove that the output does not depend on the order in which the expressions settle and is the template with each expression replaced by its value ([[ref:async.ssr.order]], [[ref:async.ssr.await-render]]); `asyncRender_rejects` covers a rejection, and `syncRender_invalid` and `syncRender_pending` synchronous reading ([[ref:async.ssr.sync-invalid]], [[ref:async.ssr.sync-pending]]).

In the core language, `SCtx.awaited` is the server context of an awaited render: an async expression (whether an expression contains `await` is ECMAScript syntax, given by the oracle `AsyncOracle.isAsync`) evaluates to the value it settles with (`awaited_eval`) or throws its rejection reason (`awaited_reject`), and any other expression is evaluated as before, also when its value is a promise (`awaited_not_async`): `{p}` renders the promise as text, not its value. `SCtx.syncRead` throws `await_invalid` at an async expression (`syncRead_eval`, `syncRead_not_async`). The context is lawful (`awaited_lawful`), so every theorem of server rendering holds for it; `async_ssr_hydrate` is `ssr_hydrate` for an awaited render when the client instantiates the fragment in the same awaited context, which is the condition of [[ref:async.hydrate.resolved]] ("once the client-side async work has produced the same values"). `async_error_failed` and `async_error_rejects` cover a rejection inside a boundary. When `transformError` throws, the boundary throws that exception without rendering its `failed` snippet (`transform_throws`), and an enclosing boundary with a `failed` snippet handles it in the same way, calling `transformError` with it (`transform_throws_enclosing`, for a boundary that is the only content of the other; [[ref:svelte-boundary.server.transform-throws]]).

### The head, custom elements and markers {#sec-annex-d-ssr-full-head}

A server render is a tree of instances (`CTree`), each with its head parts and the instances its template renders. `partsOf` puts the parts of an instance before those of its children: this is how the model states [[ref:svelte-head.hoisted]], not a theorem about it. `headOf` is the non-title parts in render order, the last title (`title_last_wins`, [[ref:svelte-head.title.server]]) and one style per component compiled with `css: "injected"`, in order of first render (`styles_once`, `styles_complete`, [[ref:css.injected.server]]), none for a custom element (`styles_no_ce`, [[ref:ce.server.no-css]]). `render_head` connects it to `resultOf`, and `ce_server_ordinary` proves that the custom element option changes only the styles of the head; the body, which [[ref:ce.server.ordinary]] is about, is not part of this model. For the markers, `hydrate_stripped` proves that hydrating the server output without its comments is hydrating a target without server output, and `hydrate_stripped_no_recover` that it fails with `hydration_failed` without `recover` ([[ref:ssr.output.markers]], [[ref:api.hydrate.no-output-no-recover]]); `hydrated_keeps_root` proves that a successful hydration keeps the start marker of the root and the nodes before it.

### The executable and the generated tests {#sec-annex-d-ssr-full-tests}

`svelte-model ssr-head` reads a tree of instances and writes the head (`contents`, `title`, `styles`, `head`); `svelte-model ssr-all` reads the input of `ssr` and writes, for each step, whether the hypotheses of `ssr_hydrate_all` and `ssr_hydrate_state` hold, `updated` (the DOM, by `realizeL` of the state that hydration leaves, after hydrating the server output of step 0 with the values of step 0 and updating the instance to the step) and `rehydrated` (the same after hydrating it with the values of step 1). `node tools/gen-lean-ssr-full-tests.js` generates four families into `tests/suite/90-formal-ssr-full/`:

- `attrs`: an element with attributes outside `attrAdm` (boolean attribute names, `hidden`, `translate`, a name with an uppercase letter). The generator leaves out a program whose hypotheses do not hold, and stops if the model's hydration of step 0 does not adopt every node with attribute repairs only (the conclusion of `ssr_hydrate_all`). On the server, the test checks the attribute names of the start tag before parsing, lowercased ([[ref:attr.server.serialize]]), and the parsed server output with the values of boolean attributes as written ([[ref:attr.server.boolean]]). On the client, it checks the DOM, that hydration adopts the elements, the DOM after an update (in the hydrate mode, `updated`), and the hydration of the server output of step 0 with the values of step 1.
- `head`: two to four components with `svelte:head` content, titles and `css: "injected"`, expanded into the tree of instances; the test checks the elements of the server head against `ssr-head`, and `document.title` and the order of the head content on the client.
- `src`: an `img` with `src` or `srcset` and another attribute, whose server output of step 0 is hydrated with the values of step 1, which change only `src` or `srcset`, and then updated to step 2, which changes only the other attribute. The test checks the DOM after hydration (the server value is kept, [[ref:attr.runtime.hydration-src]]) and the DOM after the update against `rehydrated`, without `src` or `srcset`: the model keeps the server value, since its client value did not change ([[ref:attr.runtime.update]]), but whether that update applies the unchanged client value of a kept attribute is implementation-defined (the NOTE after [[ref:attr.runtime.hydration-src]]; the reference applies it).
- `stripped`: the server output of four programs (text, `#if`, keyed `#each`, `svelte:head`) without its comments, hydrated with `recover: false` (`hydration_failed`) and with recovery; the DOM of the recovery and after an update is the model's client DOM of `ssr` for each step.

The suite holds the 30 tests of seed 1 (`--count 12`). With `node tests/harness/run.js suite/90-formal-ssr-full`, all tests pass against the reference implementation 5.59.2 (78 runs). An earlier version of the 2 `src` tests compared `src` and `srcset` after the update too, and failed, because the reference compares the client value with the server-rendered value and so sets the client value again at the next run of the element's `render` effect; this document now leaves that implementation-defined. Generated with `--count 60` and the seeds 3, 7 and 11, the `attrs`, `head` and `stripped` families pass as well (364 runs each). The generator avoids an empty String for boolean attributes: `required={''}` is the known reference failure of `tests/suite/02-markup/attr-boolean-empty-string` ([[ref:attr.server.boolean]]). `--check` fails when the suite directory is missing or `diff` reports trouble.

### Not proved and simplified in the full model {#sec-annex-d-ssr-full-not-proved}

- **Abstract algorithms.** The API (`renderComponent`, `hydrateApi`, `mountApi`, `recoverDoc`), hydratable values and the order of asynchronous output are models of their algorithms over parameters, not of the core language. Only `hydrate` is connected to the core language (`hydrate_is_api`), and asynchronous rendering through `SCtx.awaited`; the rendering of the root instance by `render`, serialization, the execution of the script and the settlement of promises are parameters. `hydrateApi` and `recoverDoc` are separate functions: the outcome of `hydrate` and its effect on the document are not one algorithm.
- **Hydratable values.** `Ser.Lawful.run_enc` assumes that the escape `escLt` keeps the meaning of the encoded text. Whether `fn` is called again for a key in production mode is not expressed, since `fn` is a completion.
- **Asynchronous rendering.** The client's asynchronous work is not modelled: `async_ssr_hydrate` assumes a client that instantiates the fragment in the awaited context. Script steps ([[ref:async.ssr.script]]) are not modelled here, but in [[ref:sec-annex-d-async-pkg-08-async-08]].
- **The head model.** `CTree` is not derived from `sRender`: the head of the core language is the content of `svelte:head` in document order ([[ref:sec-annex-d-ssr-simplifications]]), and the head theorems are about the tree of instances. Hoisting is the definition of `partsOf`.
- **Custom elements.** Only [[ref:ce.server.no-css]] and [[ref:ce.server.ordinary]], for the head, are modelled. Spread attributes are not in the core language, so [[ref:ce.data.server-spread-case]] is not modelled, and [[ref:ce.data.hydration]] is not modelled either.
- **Updates after hydration.** `realize` uses the client attributes at hydration as the previous ones, so it gives the DOM after the first update; the state after an update, for the next one, is not computed. That the DOM after an update is the view is proved only for a hydration that kept nothing (`update_realize_clean`); with kept values, the attribute and `{@html}` theorems hold. The state for the head content is not built. `hydrate_state` needs distinct node identities (`hn`), which is not proved for `mount`; the executable checks it for each step.
- **Failed boundaries.** `ssr_hydrate_all` still assumes `noFailedL` and `Inst.healthyL`.
- **The client model.** The client of `SvelteRender` sets the String value of a boolean attribute as the attribute and keeps the case of an attribute name, where the DOM sets `""` through the property ([[ref:attr.runtime.boolean]]) and lowercases the name. On the client, the generated tests compare the value of a boolean attribute as `""` and attribute names in lower case.

## The executable {#sec-annex-d-ssr-executable}

`svelte-model ssr` ([[ref:sec-annex-d-core-executable]]) reads the input of `svelte-model render` ([[ref:sec-annex-d-render-executable]]): `main`, `components` (their fragments in the JSON form of `SvelteCore`) and `steps` (the values of the root scope in each step, as source text of the tiny language), or an array of such inputs. The fragments are lowered as `render` lowers them, and their JavaScript is evaluated with the tiny oracle ([[ref:sec-annex-d-render-tiny]]) through `tinyS`: no value is a thenable (the tiny language has none), the Boolean value of a Boolean, no `transformError`, and an intrinsic as the function that does nothing. The markers are `modelMarkers`. For each step it writes:

- `body` and `head`: the server output;
- `parsed`: the canonical DOM ([[ref:sec-annex-d-render-executable]], comments left out) of `parseHtml` of the body;
- `html` and `headHtml`: the canonical DOM of `render` in the step's scope, without the special elements, and of the content of `svelte:head`;
- `hydrated`: the hydration of the server output of step 0 (parsed from its HTML) with the step's scope;
- `hyps`: whether the hypotheses of the theorems hold in the step for the instance that the client mounts in the server context: `adm` (`tadmList` and `progAdmB`), `healthy` (`Inst.healthyL`), `tsep` (`Inst.tsepL`) and `wf` (`wfList` of the body nodes). `tinyS_lawful` and `modelMarkers_ok` discharge `S.Lawful` and `M.OK`.

`svelte-model hydrate` reads the same input with `server` and `client`, two step indices, and writes the hydration of the server output of step `server` with the scope of step `client`: `{"outcome": "hydrated", "html", "head", "adopted", "actions"}`, where `adopted` says that every action adopts a node and `actions` lists `claim`, `setText`, `setAttr`, `removeAttr`, `{"createText": data}`, `createBlock` and `{"remove": count}`; `{"outcome": "recovered", "html", "head", "warnings"}`; or `{"outcome": "failed", "error", "warnings"}`.

## Generated tests {#sec-annex-d-ssr-tests}

`node tools/gen-lean-ssr-tests.js` generates programs from a seed, in twelve families: expression tags with strings that need escaping and nullish values; attributes (nullish, concatenated, escaped), `class` with `class:` directives, and `style` with `style:` directives; `#if` with `:else if` and `:else`; keyed and unkeyed `#each` over numbers and objects, with index and fallback; `#key` and `#await` of a value that is not a thenable; SVG (with `foreignObject` and `text`) and MathML; custom elements that are not defined, with `data-*` attributes; snippets and render tags; `svelte:element` with a tag that may be nullish; `svelte:head` with `meta` elements, also in an `#if`; `{@html}`; and `svelte:boundary`. Attribute values other than `data-*` are Strings, since `SvelteRender` renders other values only for `data-*` and `aria-*` ([[ref:sec-annex-d-render-simplifications]]). Each program has two steps, the second changing each state variable with probability one half, more often the ones that select a branch, the items or the tag.

For each program the generator asks `svelte-model ssr` (one batch) for the server output, the parsed body, the DOM of `render` and the hydrations, and leaves out the program, reporting it, when the parsed body differs from the DOM of `render` or the hydration of step 0 with step 0 does not adopt every node (the conclusions of `ssr_parse` and `hydrate_ssr`, which can fail only outside their hypotheses). It records in a comment of each test whether the hypotheses of `ssr_parse`, `hydrate_ssr` and `ssr_hydrate` hold for the program (`hyps`), and prints how many programs are within them. The component declares the state variables with the values of step `start` (a prop, 0 by default), wraps the template in an `output` element, has a button that assigns the values of step 1, and exports the elements and the HTML of the server output it finds before hydration. Each test (kind `runtime`, the three modes) checks:

- in the server mode, that parsing `body` and removing comments gives the model's DOM ([[ref:ssr.output.markers]]), and that parsing `head` gives the model's head content;
- in the client and hydrate modes, that the DOM is the model's, and, in the hydrate mode, that its elements are those of the server output ([[ref:api.hydrate.adopt]]) and that the head content appears once ([[ref:svelte-head.hydrate]]);
- after a click on the button, that the DOM and the head are the model's for step 1 ([[ref:api.hydrate.interactive]]);
- in the hydrate mode, for a program without `svelte:head` that the model hydrates without recovery and whose result is specified, that a second instance with the values of step 1 hydrated over a copy of the server output of step 0 has the DOM of the model's hydration, and keeps every element when the model creates and removes no block ([[ref:hydrate.text.repair]], [[ref:hydrate.attribute.repair]], [[ref:hydrate.html.kept]], [[ref:if.hydrate.mismatch]], [[ref:each.hydrate.count]], [[ref:each.hydrate.mismatch]]). This check is left out for a `svelte:element` whose tag differs between the steps, which is implementation-defined (Annex E).

Each test names one requirement of its family that the program exercises, chosen from the steps and the model's output, with [[ref:ssr.output.markers]] and [[ref:api.hydrate.adopt]]. The harness fails a client or hydrate run that emits a runtime warning, so the tests also check that these hydrations emit no `hydration_mismatch`.

`--count` (default 8 per family) and `--seed` (default 1) select the programs, `--out` the directory, and `--check` compares a fresh generation with the existing tests. The suite holds the 96 tests of seed 1; they run with `node tests/harness/run.js suite/90-formal-ssr`, and all of them pass against the reference implementation 5.59.2 in the three modes (288 runs).

## Findings {#sec-annex-d-ssr-findings}

Running the model against the reference implementation (5.59.2) gave these differences. Each item ends with its resolution in the specification. Findings 1 to 5 were found by the previous version of this model, which had its own rendering semantics, with hand-written cases and generated templates; they concern the reference and the specification, not the model, and were reproduced at the time. Findings 6 and 7 were found by the current version and reproduced with tests run against the reference.

1. **U+000D in text.** The reference server does not escape U+000D. The HTML parser turns it into U+000A, so parsing the server output of `{v}` with `v = 'a\rb'` gives the text `a\nb`, which violates [[ref:text.server.escape]]. Hydration then repairs the text ([[ref:hydrate.text.repair]]). The same holds for a constant expression that the reference folds into its template. *Resolved:* whether server rendering protects U+000D from the newline normalization of the parser is implementation-defined ([[ref:sec-text-server]], Annex E), so the reference conforms; reproduced again on 5.59.2.
2. **U+000D in attribute values.** EscapeAttribute of [[ref:sec-serializeattribute]] does not escape U+000D, so the reference conforms to [[ref:attr.server.serialize]]. Still, parsing the output gives U+000A in place of U+000D, so the HTML that parsing yields is not the HTML that the client renders ([[ref:ssr.output.markers]]). This is a gap of the specification; escaping U+000D as `&#13;` would remove the difference, as the model does. *Resolved:* SerializeAttribute is kept, and a NOTE in [[ref:sec-serializeattribute]] says that the parsed value differs until hydration applies the client value ([[ref:hydrate.attribute.repair]]); reproduced again on 5.59.2. The model's `&#13;` therefore differs from the text that SerializeAttribute writes (see the simplification "Escaping beyond the specification").
3. **Leading line feed in `pre`.** When the content of a `pre` element starts with a line feed that comes from an expression, the reference writes it directly after the start tag, and the parser drops it, so the text after parsing differs from the client text ([[ref:text.server.escape]]). [[ref:sec-annex-f-textarea-newline]] is the same defect for `textarea`. Unlike `textarea` ([[ref:html.textarea.server]]), `pre` has no requirement on the server output, and [[ref:markup.whitespace.pre-newline]] can be read as requiring the client to drop such a line feed too. The specification has to say which reading holds before this is a defect of the server or of the client. *Resolved:* [[ref:markup.whitespace.pre-newline]] now concerns the line feed written in the source text, and [[ref:markup.whitespace.pre-newline-value]] keeps a leading line feed of a value (test `02-markup/ws-pre-newline-value`); whether the server protects it is implementation-defined ([[ref:sec-text-server]], Annex E). Reproduced again on 5.59.2.
4. **Boolean attribute names on elements without the property.** For `div disabled={v}`, the reference client assigns the property `disabled` of the `div`. A `div` has no such property, so no attribute is set, while the server writes `disabled=""` and hydration keeps it. This violates [[ref:attr.runtime.boolean]] as written, which covers every HTML element that is not a custom element. The better resolution may be to narrow [[ref:attr.runtime.boolean]] to elements that have the property. *Resolved:* [[ref:attr.runtime.boolean]] now requires the property to be set, and the attribute to follow the value only where that property reflects it; the server output stays as specified by [[ref:attr.server.boolean]], the attributes after hydration are implementation-defined (Annex E), and whether the client is to set the attribute is listed in [[ref:sec-annex-f-unclear]]. Reproduced again on 5.59.2.
5. **Empty multi-part text runs.** A text run of several parts that is empty on the server gets no text node, and the client then fails to hydrate the nodes around it: it reports `hydration_mismatch` and mounts again, which violates [[ref:api.hydrate.adopt]]. Example: `<div>{a}{b}<code>{c}</code></div>` with `a`, `b` and `c` empty. The client asks for a missing text node to be created only for a run of a single expression tag (in `packages/svelte/src/compiler/phases/3-transform/client/visitors/shared/fragment.js`, `const is_text = sequence.length === 1;`, from commit 23bce2da20, "feat: skip static nodes (#12914)", read from the blame and not bisected). The model has the same hypothesis (`Inst.tsepL`) for a static text after an empty run. *Resolved:* a reference defect, [[ref:sec-annex-f-text-empty-run]] (test `18-ssr-hydration/hydrate-adopt-empty-text-run`, sveltejs/svelte#19170); reproduced again on 5.59.2.
6. **`svelte:element` whose tag becomes nullish during hydration.** For `<div><svelte:element this={tag} data-a={s}>{s}</svelte:element></div>`, server-rendered with `tag = 'b'` and `s = ''` and hydrated with `tag = null`, the reference keeps the server's `<b data-a="">` element in the document, while a client mount renders no element: the DOM after hydration is `<div><b data-a=""></b></div>` instead of `<div></div>`. The reference claims the server element before it evaluates the tag (`packages/svelte/src/internal/client/dom/blocks/svelte-element.js`, `element`), and for a nullish tag it never removes it. [[ref:svelte-element.hydrate]] applies whenever "the server-rendered element is present" and requires "the same DOM as after a client-side mount", so the reference violates it as written; but its "MUST claim that element" makes no sense for a nullish tag, and the Annex E entry for `svelte:element` covers only "a different tag name". The requirement should be split: a truthy tag claims the element, and a nullish tag removes the server element. The model removes the server element. *Resolved:* [[ref:svelte-element.hydrate]] now applies only when the client tag is truthy and equal to the server's; a different tag, including one that is nullish on one side only, is implementation-defined (Annex E), since a Svelte maintainer called keeping the server's element for a different tag expected (sveltejs/svelte#14272); whether a nullish client tag is to remove the element is listed in [[ref:sec-annex-f-unclear]]. The model's removal is one admissible behavior. Found by the generated test `element-000` (seed `1/element/0`) before the generator stopped checking tag changes.
7. **Children of SVG and MathML integration points.** [[ref:ns.children-svg]] and [[ref:ns.children-mathml]] put every child of an SVG element other than `foreignObject`, and every child of a MathML element, in the namespace of its parent. The HTML parser puts the content of the SVG elements `desc` and `title` and of the MathML text integration points `mi`, `mo`, `mn`, `ms` and `mtext` in the HTML namespace, and so does the reference client, which creates its templates by parsing HTML: in `<svg><desc><x-a>{v}</x-a></desc></svg>` and in `<math><mi><b>{v}</b></mi></math>`, the reference gives the `x-a` and `b` elements the HTML namespace in the client, server and hydrate modes. `SvelteRender` follows the requirements and creates `b` in MathML, so the model's server output of `<math><mi><b>x</b></mi></math>` is not serializable (`wfList`) and parsing it gives an HTML `b`; the generator leaves such programs out. The same holds, more broadly, for an HTML start tag that ends foreign content (`b`, `div`, `span`, `p`, ...) inside any SVG or MathML element that is not an integration point: the HTML parser closes the foreign elements first. For `<svg><g><b>{v}</b></g></svg>`, the reference client cannot even mount: its template, created by parsing HTML, has `b` as a sibling of `svg`, and the generated code then fails with `TypeError: Cannot set properties of null (setting 'textContent')` in the client and hydrate modes (checked on 5.59.2 with a temporary test). The requirements should probably follow the parser: either such content is an error, or it gets the namespace that the parser gives it. *Resolved:* [[ref:sec-namespace-foreign-breakout]] defines the elements outside foreign content, exempts them from [[ref:ns.children-svg]] and [[ref:ns.children-mathml]] ([[ref:ns.foreign-breakout]]), and leaves their namespace and placement implementation-defined (Annex E), since the reference itself gives them the namespace of their parent with `fragments: 'tree'`; they must still be rendered and updated ([[ref:ns.foreign-breakout.render]]), and the crash is a reference defect, [[ref:sec-annex-f-ns-foreign-breakout]] (tests `02-markup/ns-foreign-breakout` and `02-markup/ns-integration-point`).

The model also showed edge cases that it leaves out of its subset rather than tests:

- **Attribute names that differ only in case.** `a={1} A={2}` compiles; the server writes both, the parser keeps the first, and the client keeps the last.
- **`</script>` in nested script content.** A static text that contains `</script>` in a nested `script` element ends the element early when the server output is parsed.
- **Static values of boolean attributes, and attributes without a value.** Read literally, SerializeAttribute ([[ref:sec-serializeattribute]]) writes `disabled=""` for the static `disabled="false"` (step 5) and `title="true"` for a `title` attribute without a value (step 6, since EvaluateAttributeValue gives true), while the client sets the static text, or the empty String ([[ref:attr.runtime.static]]). The reference most likely writes the static text and the empty String, but this was not verified. The model leaves these attributes out (`attrAdm`).

## Simplifications {#sec-annex-d-ssr-simplifications}

- **The client model's limits.** Everything that `SvelteRender` leaves out or simplifies ([[ref:sec-annex-d-render-simplifications]]) is left out or simplified here too: among others spread attributes, most bindings, transitions, `svelte:options`, and attribute values that are not Strings except for `data-*` and `aria-*`.
- **Admissible attributes.** The theorems of this section cover only `attrAdm` attributes: no boolean attribute name, `hidden`, `translate`, attribute without a value, name with an uppercase letter, or two-way binding ([[ref:sec-annex-d-ssr-render]]). `ssr_hydrate_all` removes this hypothesis for hydration ([[ref:sec-annex-d-ssr-full-attrs]]); `ssr_parse` still needs it.
- **Canonical `class` and `style`.** The server writes `class` as the set of tokens and `style` as the list of declarations of the client, in a canonical form ([[ref:sec-annex-d-ssr-dom]]), not the String that SerializeAttribute writes for a `class` or `style` attribute without directives; the tests compare tokens and declarations.
- **Pending states on the server.** The server renders the pending fragment of an `#await` block for a thenable, and the theorems cover it, but the tiny oracle has no thenables, so the executable and the tests exercise only [[ref:await.server.value]]. A boundary's `pending` snippet is not in `SvelteRender`'s core language, so [[ref:svelte-boundary.server.pending]] and [[ref:svelte-boundary.hydrate.pending]] are not modelled.
- **Failed boundaries.** The server renders a `failed` snippet when `transformError` is given; the theorems exclude it and the executable has no `transformError`.
- **Head.** The head content is the content of the `svelte:head` elements in document order, each in its own head block; the hoisting of `title` ([[ref:svelte-head.title.server]], [[ref:svelte-head.server.order]]) is not modelled in the core language; it is modelled over a tree of instances in [[ref:sec-annex-d-ssr-full-head]]. There is one head marker, so the content of a `svelte:head` claims the first head block after the previously claimed one; the reference marks each head block with a hash of its component and looks for that hash from the start of the head. A difference inside a claimed head block is a hydration mismatch of the whole `hydrate`.
- **Namespaces and the parser.** The adjustment of SVG attribute names and of foreign attributes, `annotation-xml`, `mglyph`, `malignmark` and the SVG integration points `desc` and `title` are not modelled; the admitted names avoid them ([[ref:sec-annex-d-ssr-parse]]). More generally, the generator leaves out elements outside foreign content ([[ref:sec-namespace-foreign-breakout]]), whose namespace and placement are implementation-defined; `SvelteRender` gives them the namespace of their parent, as the reference does with `fragments: 'tree'`. The tokenizer switches to RAWTEXT by name, for HTML `script` and `style` only.
- **Pure oracle, shared by the client and the server.** Template expressions are evaluated by the same oracle on both sides, so a difference between the client and the server that the specification allows cannot occur in the model.
- **Evaluate, then claim.** Hydration instantiates the whole fragment before it claims nodes, where the runtime interleaves the two. An exception thrown during hydration is reported before any node is claimed. Recovery mounts in the client context (`S.toRCtx`).
- **No node identity.** The model returns DOM values. That hydration keeps the server-rendered nodes is expressed by the log of actions (`HAction.adopting`), not by identities; the generated tests check identities against the reference.
- **Attribute repair removes what the client does not render.** An attribute that the server rendered and that the client does not render at all is removed. Whether it is removed is implementation-defined ([[ref:sec-hydration-repairs]]); the reference keeps it. For the model's own output with the same scope the two coincide (`repairAttrs_same`).
- **Static parts.** Hydration keeps the element names of the server, also for a `svelte:element` whose tag changed, a choice that Annex E allows ([[ref:sec-hydration-repairs]]). A static text is repaired like any other text: its data is set when it differs from the server's.
- **`{@html}` with an empty client value.** When the client String of an `{@html}` tag is empty and the server rendered a non-empty value, the model keeps the server content as in [[ref:hydrate.html.kept]]. This case is implementation-defined ([[ref:html-tag.hydrate.mismatch]], Annex E); the reference emits `hydration_mismatch` and renders the component again.
- **Repairs at block level.** A difference of opening marker makes the whole block render again, and an `#each` block keeps only the common prefix of the server's and the client's items. A node left over inside an element is a hydration mismatch.
- **Separated empty runs.** The hydration of an empty text run creates its text node and does not look at the next server text; the theorems assume that no server text follows an empty run (`Inst.tsepL`, finding 5). The executable reports `tsep` for each step; it holds for all 96 programs of seed 1.
- **Escaping beyond the specification.** U+000D is escaped as `&#13;` in texts and attribute values, and a `pre` element whose content starts with a line feed gets an extra one ([[ref:sec-annex-d-ssr-findings]]). For text this is an implementation-defined choice ([[ref:sec-text-server]]); for attribute values it differs from the text that SerializeAttribute writes ([[ref:sec-serializeattribute]]), not from the value that parsing yields.
- **Unserializable content.** U+0000 is excluded (`wfList`): the parser drops it from text and replaces it in attribute values. Raw text content contains no `<` and no U+000D, and comment data contains no `-`, `>` and `<`.
- **Markers.** The model's markers ([[ref:sec-annex-d-ssr-markers]]) are not those of the reference implementation.

## Extension: specification markers, all attributes and later updates {#sec-annex-d-ssr-ext}

Files `SsrExtMarkers.lean`, `SsrExtMarkersAll.lean`, `SsrExtParse.lean`, `SsrExtUpdate.lean`, `SsrExtUpdateRun.lean` and `AxiomsSsrExt.lean` (every theorem of the five files, with `#guard_msgs`). They close part of the gaps of [[ref:sec-annex-d-ssr-full-not-proved]].

### Specification markers {#sec-annex-d-ssr-ext-markers}

The theorems of [[ref:sec-annex-d-ssr-theorems]] assume `Markers.OK`, under which every two branches of every block have different opening markers. `Markers.Spec` asks only what [[ref:sec-hydration-markers]] and the block clauses need: every marker can be written in a comment ([[ref:ssr.output.markers]]); opening markers are recognized and the end and item markers are not, and differ; and the branches of one block have different opening markers (`#if`, the else fragment of `#each`, the three clauses of `#await`, `svelte:element` with and without an element, a boundary and its `failed` snippet: [[ref:if.hydrate.mismatch]], [[ref:each.hydrate.mismatch]], [[ref:await.hydrate.mismatch]], [[ref:svelte-boundary.hydrate.failed]]). Markers of different blocks may coincide. `Markers.OK.spec` shows that `Markers.OK` implies `Markers.Spec`. `refMarkers` uses only the texts of the reference implementation (`[`, `[!`, `[?`, `]` and the empty item marker); it satisfies `Markers.Spec` (`refMarkers_spec`) and not `Markers.OK` (`refMarkers_not_ok`: `#if` and `#key` share `[`). Its `[?` for the catch clause of `#await` is the model's: the reference's server writes only `[` or `[!` for `#await` and never renders the catch clause.

The namespace `SvelteSSR.SpecM` checks again, under `Markers.Spec`, every hydration theorem of the library that assumed `Markers.OK`:

- in `SsrExtMarkers.lean`, the claim lemmas and `hydrate_ssr`, `ssr_hydrate`, `hydrate_ssr_update`, `hydrate_if_mismatch`, `block_mismatch_srv` (now for two branches with different opening markers), `hydrate_await_mismatch`, `hydrate_each_mismatch_items`, `hydrate_each_mismatch_else`, `hydrate_each_fewer`, `hydrate_each_more` and `hydrate_html_kept`;
- in `SsrExtMarkersAll.lean`, the claim of server output with any attributes and `hydrate_ssr_all`, `hydrate_ssr_kids`, `ssr_hydrate_all` ([[ref:sec-annex-d-ssr-full-attrs]]), `hydrate_state`, `ssr_hydrate_state` ([[ref:sec-annex-d-ssr-full-update]]) and `async_ssr_hydrate` ([[ref:sec-annex-d-ssr-full-async]]).

Their proofs are those of the original files with `hM : M.Spec`: they never use more. The originals are not edited, so the proofs are duplicated; since `Markers.OK.spec` gives `Markers.Spec`, the original theorems are corollaries of the `SpecM` ones, and could be replaced by them.

As before (`HydrateProofs.hydrate_ssr` already had no such hypothesis), `SpecM.hydrate_ssr` has no `Inst.healthyL` hypothesis, so it covers instances that show the `failed` snippet of a boundary. What is new is that this holds with the reference's `[?` text for that snippet.

### All attributes {#sec-annex-d-ssr-ext-parse}

`ssr_parse_all` drops the admissibility hypothesis (`tadmList`) of `ssr_parse`, for the shape of the output only. Take any fragment that the client instantiates in the server's context, where the server shows no `failed` snippet and its output is serializable. Then `render` gives a DOM, and the parser gives back exactly the server's `body` nodes. Without markers and empty texts, these nodes have the shape of the client's DOM (`ARel AnyAttrs`, where `AnyAttrs` relates any two attribute lists): the same texts, `{@html}` markup, element names, namespaces and nesting. It is a composition of `sRender_shape` and `parse_serialize` and relates no attribute value. The values are covered by hydration instead: `ssr_hydrate_all` and `SpecM.ssr_hydrate_all` ([[ref:sec-annex-d-ssr-full-attrs]]) give, under `Markers.OK` and under `Markers.Spec` respectively, the attributes of every element after parsing and hydration.

### Later updates of the hydrated DOM {#sec-annex-d-ssr-ext-update}

`HState.advance` computes the state that an update leaves, so the updates after hydration can be chained (`HState.advanceSeq`); `FullUpdate.lean` stops after the first one.

- `realizeL_advance_fixed`: for instances with distinct identities, `realizeL (st.advance xs) xs = realizeL st xs`. The state advanced past an update shows, for the same instances, the DOM that the update left; so `advance` is the state of that DOM, and the next update patches it.
- `UpdRun` is a run of updates of `SvelteRender.update` from the hydrated instance, and `HState.domSeq` the DOM after each of them. `updRun_views`: every instance of a run is well formed, and each update of a healthy instance has the view of `render` in its scope ([[ref:api.hydrate.interactive]]).
- `patchSeq_lookup`: after any sequence of updates, an attribute has its DOM value while its client value never changed, and the last client value after a change ([[ref:attr.runtime.update]]).
- `hydrated_attr_value_seq` (on attribute lists) and `hydrated_updates_attr` (on the state that hydration leaves): after hydration and any number of updates, an attribute of an element kept by identity has the last client value, except `src`, `srcset` and the `href` of `link` while their client value has not changed since hydration: these keep the server value of the target ([[ref:hydrate.attribute.repair]], [[ref:attr.runtime.hydration-src]], [[ref:attr.runtime.update]]).
- `realize_advanceSeq_elem`: an element that every update keeps by identity has the attributes of `patchSeq` after the last update.
- `hydrate_then_updates` is the chain, end to end, under `Markers.Spec`: hydration succeeds and leaves `realizeL st is` for a state recorded from the target; for every run of updates of `SvelteRender.update`, the updates have the views of `render` (`ViewsOK`), the DOM after them is `domSeq`, and every kept element has the attributes of `hydrated_updates_attr`.
- `html_updates_keep`: an `{@html}` tag whose value stays strictly equal through a run of updates of `uNode` (`HtmlRun`) keeps the server nodes that hydration kept ([[ref:hydrate.html.kept]], [[ref:html-tag.update]]). `html_update_replaces` covers the first update that changes the value.

### Generated tests {#sec-annex-d-ssr-ext-tests}

`tools/gen-lean-ssr-renderer-ext-tests.js --lib ssr` writes `tests/suite/90-formal-ssr-renderer-ext/update-NNN`. The expected values come from `tools/lean-ssr-renderer-ext-run.lean`. For attributes it runs `repairAttrs` and `patchSeq`. For `{@html}` it runs `SvelteRender.uNode` with the tiny oracle for each update and `realize` of the state advanced past the previous updates. Each test hydrates an element with `src`, `srcset`, `href`, `title`, `alt` and `data-n` attributes and an `{@html}` tag; their server values differ from the client's. It then updates them two to four times and compares the DOM after hydration and after each update. A kept value whose client value has not changed is left out after an update: whether an effect run applies it is implementation-defined (the NOTE after [[ref:attr.runtime.hydration-src]]). The model follows [[ref:attr.runtime.update]] and keeps it. All 8 tests pass against `svelte` 5.59.2, and so do 30 more of seed 5.

### Not proved, and simplifications {#sec-annex-d-ssr-ext-not-proved}

- **Placement of markers.** `refMarkers` has the texts of the reference markers, not their placement. `[?` carries no value, where the reference writes the transmitted value of a failed boundary after it, and the model also uses `[?` for the catch clause of `#await`, which the reference's server never renders. Markers of other blocks, the separators of `#each` items and the root marker are the model's.
- **Duplicated proofs.** The `SpecM` theorems repeat the proofs of the `Markers.OK` theorems instead of generalizing them, because the original modules belong to other parts of this annex.
- **Failed boundaries.** The model hydrates the server's `failed` snippet only when the client instance shows the same snippet. The client evaluates the content of the boundary to get there, where [[ref:svelte-boundary.hydrate.failed]] forbids it. The value transmitted by the server, `onerror` in a microtask ([[ref:svelte-boundary.hydrate.failed-onerror]]) and the reset function are not modelled. The server side (`sRender_shape`, `ssr_parse_all`) still assumes `noFailedL`.
- **Shape only.** `ssr_parse_all` relates the parsed output to the client's DOM up to attributes, by `ARel AnyAttrs`; it says nothing of attribute values. They are covered only through hydration (`ssr_hydrate_all`).
- **Updates.** Only attributes and `{@html}` are followed through later updates. Blocks, texts and other repairs are followed only through the first update. The DOM after an update is `realize` of the advanced state: `realizeL_advance_fixed` justifies the state, but the DOM itself is not computed by a model of DOM operations. A kept `src` after an effect run follows [[ref:attr.runtime.update]], one of the two readings that the NOTE after [[ref:attr.runtime.hydration-src]] allows.
- **Not done here:** the head of the core language with hoisting, the client's async work during hydration and [[ref:ce.data.hydration]] are taken up in [[ref:sec-annex-d-ssr-int]] (hoisting as a transformation of the program, async work only after every settlement, custom element data as a separate model), within the limits stated there; `render` of the root instance and the serialization of hydratable values in the core language are still parameters of the API models.

## Integration: attribute values, hoisting, failed boundaries, the root render and the client's async work {#sec-annex-d-ssr-int}

`SvelteSSR/SsrIntAttrs.lean`, `SsrIntHead.lean`, `SsrIntFailed.lean` and `SsrIntRoot.lean` connect parts of this model that were separate, with the existing machines (`sRender`, `ssrTree`, `mount`, `mNode`, `render`, `claimNode`, `hydrate`). `AxiomsSsrInt.lean` audits their 86 theorems. Some theorems only read a definition or instantiate an earlier theorem; the subsections say which.

### Attribute values of the parsed server output {#sec-annex-d-ssr-int-attrs}

`AttrsBy S` relates two attribute lists when they are the server's (`srvData`) and the client's (`attrsOf`) attributes computed from one attribute list in one scope. The relation does not use the element's name, and it quantifies the namespace, tag, spread flag, scope and attribute list. `sRender_vals` is `sRender_shape` with `AttrsBy S` in place of `AnyAttrs`.

- `ssr_parse_values`: for the same hypotheses as `ssr_parse_all`, the parsed `body` and the head of the server output are related to the client's DOM by `ARel (AttrsBy S)`: for every element of the parsed output, its attributes and the client's attributes of the element at the same position are computed from one attribute list in one scope. The theorem states that such a list exists. It does not state that it is the element's own list in the program.
- `attrsBy_value`: for an attribute that is not `class` or `style`, not overridden by a later attribute of the same name, and of an element without the rules of a spread (`spread = false`), the value of the server's attribute list is `srvAttrVal`, and the client's is `attrString` ([[ref:attr.server.serialize]], [[ref:attr.runtime.stringified]]).
- `attrsBy_string`, `attrsBy_nullish`: the server and the client have the same value for an expression whose value is a String (not a boolean attribute, `hidden`, `translate` or a binding), and the same absence for a nullish value ([[ref:attr.runtime.nullish-removed]]). So for these attributes, the parsed server output is the client's DOM by value, without hydration. `attrsBy_boolean_truthy`: the server writes the empty String for a truthy boolean attribute ([[ref:attr.server.boolean]]).

### The head with hoisting {#sec-annex-d-ssr-int-head}

`hoistF` moves the `svelte:head` elements of a template to its start, and `hoistP` does this for every component of a program ([[ref:sec-svelte-head-order]]; a `svelte:head` is only at the top level of a component, [[ref:svelte-head.placement]]). Hoisting is thus encoded as a transformation of the program, not as a step of the machines, and the server and the client are the existing machines run on the hoisted program. The theorems are consequences of this encoding (`sList_append` and filters over it):

- `sList_hoist`: the output of a hoisted template is the output of its `svelte:head` elements followed by that of its other nodes. Its body is the body of the template as written, and its head is the head content of the `svelte:head` elements followed by that of the other nodes ([[ref:svelte-head.hoisted]], [[ref:svelte-head.server.order]]).
- `head_before_components`: for a template `pre ++ h :: post` whose only `svelte:head` is `h`, the hoisted head is the content of `h`, then the head content of `pre`, then that of `post`. Written as is, it would be `pre`, `h`, `post`.
- `comp_hoisted`: in the hoisted program, the output of a component instance is the output of its own `svelte:head` followed by the rest of its template, so its head content comes before that of every component it renders ([[ref:svelte-head.hoisted]]).
- `ssr_hydrate_hoisted` is `ssr_hydrate_all` instantiated with the hoisted program. It holds for any program and adds nothing about hoisting. That the client mounts `hoistP P` is an assumption of the model.

### Failed boundaries with the transmitted value {#sec-annex-d-ssr-int-failed}

`Tx` is the serialization of a value (`JSON.stringify` and `JSON.parse`, ECMAScript oracles). `escJ` replaces `<` and `>` with `\u003c` and `\u003e`, as the reference does. `Tx.Lawful` states two properties of ECMA-262 for a text `t` that `JSON.stringify` returns: `JSON.parse` of `escJ t` is `JSON.parse` of `t` (in such a text, `<` and `>` occur only inside string literals), and `t` contains no U+000D and no U+0000 (QuoteJSONString escapes them). The first law is false for texts that `JSON.stringify` cannot return, so it is stated only for its results. `srvBoundaryTx` renders a boundary on the server and writes `escJ` of the serialized value of `transformError` after the opening marker of the failed snippet; `srvBoundaryTx_erase` proves that, without the value, it is the `.boundary` case of `sNode`. `hydrateBoundary` hydrates a boundary: when the opening comment is the failed marker, it parses the value from the comment, instantiates the failed snippet with that value and the boundary's reset, claims the server's nodes, and queues `onerror`. It never reads the content of the boundary.

- `escJ_no_lt`, `escJ_no_gt`: the serialized value contains no `<` and no `>`.
- `steps_comment_any`, `parse_comment_cons`: the parsing model reads `<!--`, any data without `>` and U+0000, and `-->` as one comment with that data, and parsing a comment with such data followed by serializable nodes gives them back. The data may contain `-`, `--` and `<`, which the round trip `parse_serialize` excludes.
- `srvBoundaryTx_failed`: when the content throws and `transformError` returns e', the output is the failed marker with `escJ` of the serialization of e', then the failed snippet rendered with e' and a function that does nothing, then the separator and the closing marker ([[ref:svelte-boundary.server.failed]]).
- `hydrateBoundary_failed_as_client`: when `hydrateBoundary` succeeds on a failed marker, the instance is the one that `mNode`, the client's instantiation, creates for the boundary when its content throws the parsed value, whatever the content; the claims are those that `claimNode`, the claim of `hydrate`, makes for that instance on the same nodes with the marker without the value; and the only task is `onerror` with the value and the reset ([[ref:svelte-boundary.hydrate.failed]], [[ref:svelte-boundary.hydrate.failed-onerror]]). `hydrateBoundary_content_as_client` and `hydrateBoundary_of_client`: on the marker of the content, `hydrateBoundary` succeeds exactly when `mNode` instantiates the content and `claimNode` claims the server's nodes, with the same instance and claims.
- `hydrateBoundary_ignores_content` and `hydrateBoundary_value` read the definition: the failed branch does not use the content, and returns the parsed value and the `onerror` task.
- `ssr_hydrate_failed`: from the throwing content on the server to the client, with the target given as the failed marker, nodes related to the snippet's output by `ARel AnyAttrs`, and the end markers. Hydrating it with any content `cs'` claims every node with attribute repairs only, leaves the client's DOM of the snippet with the value `JSON.parse(JSON.stringify(e'))`, and queues `onerror` once with that value. It assumes that the snippet renders the same with e' and with that value (`hsame`).
- `ssr_parse_hydrate_failed`: the same, end to end through HTML. When the snippet's output, the end markers and the nodes that follow are serializable, parsing the HTML text of the server output gives the failed marker with the escaped text as one comment, then exactly those nodes ([[ref:svelte-boundary.server.failed-serialization]]: no comment ends early and no node is injected), and hydrating that parsed target is as in `ssr_hydrate_failed`.

### The client's async work, `render` of the root instance and custom element data {#sec-annex-d-ssr-int-root}

- **The client's async work, after its promises have settled.** `hydrateAsync` is `hydrate` in the awaited context of `oracleOf`, the oracle built from the list of the client's settlements: hydration starts once all of them have settled, and no machine processes a settlement while hydration runs. `hydrateAsync_perm` (the order of the settlements does not change the oracle) is a property of that construction, not an invariant of hydration states. `hydrateAsync_resolved` is `ssr_hydrate_all` instantiated with `oracleOf C evs = A`, the equality of the whole oracle ([[ref:async.hydrate.resolved]]). The client's async work during hydration, with promises pending when hydration starts, is not modelled.
- **`render` of the root instance.** `coreComponent` is RenderInstance ([[ref:sec-renderinstance]]) for a fragment of the core language: `ssrTree`, as the parameter `Api.Component` of `FullApi.lean`. `core_render_sync`: the result of `render` read synchronously. `core_render_hydrate`: the `body` String of that result, parsed and hydrated, adopts every node ([[ref:api.hydrate.adopt]]); the head nodes given to hydration are those whose serialization is the `head` String of the result, which is not parsed. `core_render_hydratables`: an awaited render with SerializeHydratables (`hydrOf`) and a table that is not empty has the script of the table followed by the head content as its `head`, and the body as its `body` ([[ref:api.hydratable.server.script]], [[ref:ssr.output.order]]). The table is a parameter.
- **Custom element data** ([[ref:ce.data.hydration]]), as a separate model. `ceHydrate` performs SetCustomElementData (`setCEData`, [[ref:sec-setcustomelementdata]]) for every attribute of a custom element, with the client's values and a fresh memo, on an attribute list that stands for the element claimed from the server. `ceMount` is `ceHydrate` on an empty list. The theorems restate the definition: `ceHydrate_as_client` (the property assignments are those of `ceMount`) is `rfl`; `ceHydrate_attr` and `ceHydrate_server_attr` (an attribute that it sets or removes has the client's value, one that it does not touch keeps the server's value) are the fold lemma of `ceApply`; `ceHydrate_prop` (a setter of a defined element receives the client's value) reads the first step of `setCEData`. `ceHydrate` is not connected to `hydrate`: there, and in `SvelteRender.mount`, a custom element is an ordinary element, and hydration repairs its attributes to the client's Strings (`repairAttrs`), including an attribute whose value `ceHydrate` assigns to a property.

### Generated tests {#sec-annex-d-ssr-int-tests}

`tools/gen-lean-ssr-int-tests.js` writes `tests/suite/90-formal-ssr-int`, with the front end `tools/lean-ssr-int-run.lean`:

- `failed-NNN`: values with `-->`, `--!>`, `<!--`, `</p>` and `</script>` in their Strings, returned by `transformError`, that survive the JSON round trip. The model computes the escaping (`escJ`, checked with `escJ_no_lt` and `escJ_no_gt`). The other expectations are written in the generator from the statements of the theorems; `hydrateBoundary` is not executed. The parsed server output is the failed snippet and nothing else (`ssr_parse_hydrate_failed`). Hydration adopts its elements, does not evaluate the content (`hydrateBoundary_failed_as_client`), and calls `onerror` once, after `hydrate` returns, with `JSON.parse(JSON.stringify(v))` (`hydrateBoundary_value`).
- `hoist-NNN`: components whose `svelte:head` comes after components they render. The head order on the server, after `mount` and after `hydrate` is `hoisted`, the order that the runner computes with `sRender` on `hoistP` of the program. After `hydrate`, the head nodes are the server's.
- `ce-NNN`: a custom element, defined with setters or not defined, whose attributes have Strings, objects, undefined and null as values. It is mounted, then the server output of these values is hydrated with other values. The setter calls, properties and attributes are those that the runner computes with `ceMount` and `ceHydrate`. Attributes that only the server rendered are not compared: whether hydration removes them is left open by [[ref:sec-hydration-repairs]] (`ceHydrate_server_attr`).

All 18 tests pass against `svelte` 5.59.2 (client, server and hydrate modes).

### Findings {#sec-annex-d-ssr-int-findings}

- When `transformError` returns undefined (or a function or a symbol), `JSON.stringify` returns undefined, and the reference's server throws a `TypeError` from `json.replace` (`#serialize_failed_boundary` in `packages/svelte/src/internal/server/renderer.js`) instead of rendering the failed snippet. The value that hydration receives, `JSON.parse(JSON.stringify(v))` ([[ref:sec-svelte-boundary-hydration]]), is not defined for such a v either, and the documentation of the reference requires a value that `JSON.stringify` serializes, so the clause now leaves what server rendering does for such a value implementation-defined, and Annex F lists it as unclear ([[ref:sec-annex-f-unclear]]). The model takes `Tx.stringify` as partial and proves nothing for these values.
- [[ref:svelte-boundary.server.failed-serialization]] said that "hydration MUST receive the original value", while the text before it defines the value that hydration receives as `JSON.parse(JSON.stringify(v))`. The two differ for a value that the JSON round trip changes (for example an object with an undefined property, or a Date). The requirement now refers to the defined value. The model follows the definition; the generated tests use values that the round trip preserves.
- During hydration, an attribute that the server rendered for a value that the client assigns to a property stays, for example `foo="[object Object]"` on a custom element whose setter `foo` receives an object, while a client mount has no such attribute. This conforms to [[ref:ce.data.hydration]] and [[ref:sec-hydration-repairs]]; `ceHydrate_server_attr` states it.

### Not proved, and simplifications {#sec-annex-d-ssr-int-not-proved}

- **Placement of markers.** The new theorems hold for any `Markers.OK`. Hydration with the specification's marker texts and placement (`Markers.Spec`) is not redone for them, and the placement of markers stays the model's.
- **Attribute values.** `ssr_parse_values` states that each element's attributes come from one attribute list and scope, not that it is the element's own list. The values are compared through `attrsBy_value` only for attributes that are not overridden later, not `class` or `style`, and of elements without the rules of a spread (not `svelte:element`). Values are equal without hydration only for Strings and nullish values. For booleans other than a truthy value, `hidden`, `translate` and other enumerated values, the server's and the client's Strings differ, and hydration repairs them (`ssr_hydrate_all`); for a boolean, the client model writes the String of the value.
- **Failed boundaries.** `ssr_hydrate_failed` and `ssr_parse_hydrate_failed` assume that the failed snippet renders the same with the server's value and with the parsed one (`hsame`). `srvBoundaryTx` and `hydrateBoundary` are not cases of `sRender` and `hydrate`: `hydrateBoundary_failed_as_client` relates them through `mNode` and `claimNode`, but `hydrate` itself still claims a failed boundary only with the marker without a value, and the other theorems still assume `noFailedL`. The end-to-end theorem puts the boundary at the start of the parsed nodes, not inside a page. `onerror` is a queued task: the model does not order it against other microtasks. The reset function is the client's `reset` and is not run.
- **Hoisting.** `hoistP` is a transformation of the program, not a step of `mount` or `sRender`. That the client mounts the hoisted program is assumed. Titles ([[ref:svelte-head.title.server]]) are not modelled.
- **Async.** `hydrateAsync` hydrates once all the client's promises have settled. Hydration that starts before they settle, and pending snippets on the client, are not modelled.
- **`render`.** The core language has no `hydratable` call, so the table is given to `coreComponent`; the encoding of values (`Ser`) stays a parameter. `coreComponent` starts no async work and registers no `onDestroy` callback. The `head` String is not parsed.
- **Custom element data.** `ceHydrate` runs on an attribute list and is not connected to `hydrate`, which treats a custom element as an ordinary element. The upgrade of the element, the SetterNames cache across elements ([[ref:sec-setternames]]) and spreads are not modelled.
- **Not done:** later updates beyond attributes and `{@html}` (a model of DOM operations); hydration with the specification markers for the new theorems; the client's async work while hydration runs; custom element data inside `hydrate`.

## Hydratable values: a model of the encoding and the table of a render {#sec-annex-d-ssr-hydser}

[[ref:sec-annex-d-ssr-full-hydratable]] keeps the encoding of hydratable values as a parameter `Ser` with the laws `Ser.Lawful`. `SvelteSSR/HydSerText.lean`, `SvelteSSR/HydSer.lean` and `SvelteSSR/HydSerProps.lean` give it a concrete model, `hser`, and prove its laws, so that the theorems of [[ref:sec-annex-d-ssr-full-hydratable]] that assume `Ser.Lawful` (`transfer`, `script_parse` and the theorems built on them) hold for it without that assumption. (`core_render_hydratables` of [[ref:sec-annex-d-ssr-int-root]] does not assume `Ser.Lawful`, so `hser` adds nothing to it.) `SvelteSSR/HydTable.lean` runs `hydratableSrv` over a given list of calls of a render, and `SvelteSSR/HydTableSer.lean` instantiates that run with `hser`. `SvelteSSR/AxiomsHydSer.lean` has a `#guard_msgs` for each of their 84 theorems, all with the standard axioms only.

- **Values** (`JV`, [[ref:sec-hydratable-serialize]]): `undefined`, `null`, Booleans, Numbers, BigInts, Strings, arrays, plain objects (keys in order), `Map`, `Set`, `Date`, `RegExp`, `URL`, and promises (whether settled before the content is produced, and with which fulfillment value or a rejection); symbols, functions and instances of other classes, which are not serializable. Numbers and BigInts are values of an oracle (`NumO`, `BigO`) with a text form and its reading back: `NumO.Lawful` is the law of ECMA-262 Number::toString and StringToNumber that reading the text of a Number gives the Number back (-0 excepted, whose text is `0`, Number::toString note 2, so `-0` is written apart). The law is satisfiable: the identity oracle on texts of the generator's front end satisfies it.
- **Serialization** (`ser`, `SV`): what [[ref:sec-hydratable-serialize]] step 2 keeps: the structure and primitives, each promise by the serialization of its fulfillment value, or the absence of one. `ser` fails exactly on a value with a symbol, a function or an instance of another class outside the fulfillment values of promises (step 1). `deser` is the value that the client reconstructs: every promise is settled.
- **Text** (`enc`, `run`): the entries as the text of a classic script, `[["key", expr], …]`, with `expr` an expression of a small grammar (`JE`): words, String literals escaped with `\"`, `\\`, `\n` and `\u` escapes for U+0000, U+000D and `<`, arrays and calls. `void 0`, `Number("…")`, `BigInt("…")`, `Object.fromEntries([…])`, `new Map([…])`, `new Set([…])`, `new Date(Number("…"))`, `new RegExp("…", "…")`, `new URL("…")`, `Promise.resolve(…)` and `Promise.reject()`. `run` reads the text back with a parser of that grammar (`readAll`) and reconstructs the entries. It stands for the execution of the text by ECMAScript. That the two agree is not proved; the test generator checks it on every value it draws ([[ref:sec-annex-d-ssr-hydser-tests]]).

### Theorems {#sec-annex-d-ssr-hydser-theorems}

The substantive results are the round trip of the text (`readAll_prE`), the laws of `hser` (`hser_lawful`), `deser_ser_plain`, `ser_eq_iff`, `rejFree_settled` and the theorems of the table below. `ser_none_iff` and `deser_ser` characterize `ser` and `deser` in terms (`bad`, `settled`) that are defined case by case in parallel with them, so they are close to restatements of the definitions and are not counted as invariants.

- `readAll_prE`: the parser reads back every printed expression, and the printed text has no `<`, U+0000 or U+000D (`prE_safe`), so `escLt` leaves it unchanged (`escLt_id`).
- `hser_lawful`: for lawful Number and BigInt oracles, `hser` satisfies `Ser.Lawful`, so the laws of [[ref:sec-annex-d-ssr-full-hydratable]] are theorems for it, not assumptions:

  ```lean
  theorem hser_lawful (hO : O.Lawful) (hB : BO.Lawful) : (hser O BO).Lawful
  ```

- `ser_none_iff` ([[ref:api.hydratable.server.unserializable]]): `ser v = none ↔ bad v = true`, where `bad` finds a symbol, a function or an instance of another class outside the promises.
- `deser_ser`, `deser_ser_plain` ([[ref:sec-hydratable-serialize]] step 2): `ser v = some s → deser s = settled v`, the value with each promise settled with its fulfillment value; a value without promises is reconstructed equal (`deser s = v`).
- `ser_same_time`, `ser_eq_iff` ([[ref:api.hydratable.server.clobbering]], [[ref:api.hydratable.server.clobbering-equal]]): values that differ only in when their promises settle serialize identically; two serializable values serialize identically exactly when their settled values are equal:

  ```lean
  theorem ser_eq_iff (v w : JV N B) (s s' : SV N B) (hv : ser v = some s) (hw : ser w = some s') :
      s = s' ↔ settled v = settled w
  ```

- `transfer_hser`, `transfer_render_ok` ([[ref:api.hydratable.client.transferred]], [[ref:api.hydratable.server.promise]]): for any table that `hydratableSrv` can build (`TableOK`), the script element serialized, parsed and executed makes `hydratable` return, for a key of the table, the server's value with each promise settled, without calling `fn` and without a warning. When `serializeHydratables` succeeded, that value has no rejected promise:

  ```lean
  theorem transfer_render_ok (hO : O.Lawful) (hB : BO.Lawful) (dev : Bool) (nonce : Str) (hash : Bool)
      (t : Table (JV N B) (SV N B)) (hok : TableOK (hser O BO) t) (hn : ∀ c ∈ nonce, c ≠ '\x00')
      (el : DNode Unit) (hs : (serializeHydratables (L := Unit) (hser O BO) nonce hash t).2 = .ok (some el))
      (key : String) (ent : Entry (JV N B) (SV N B)) (hf : Table.find t key = some ent)
      (fn : Except E (JV N B)) :
      hydratableCli (hser O BO) dev true
          ((hser O BO).run (scriptOfParsed (parseHtml (serList [scriptElem (L := Unit) (hser O BO) nonce hash t]) :
            List (DNode Unit)))) key fn = .ok (settled ent.value) false [] ∧
        rejFree (settled ent.value) = true
  ```

### The table of a render {#sec-annex-d-ssr-hydser-table}

A render's calls of `hydratable` are a list of keys with the outcome of `fn` (`Call`), in the order in which the render makes them. `srvRun` runs `hydratableSrv` over them from a table, and `cliRun` runs `hydratableCli` over a client's calls during hydration. The list is given: it is not produced by `sRender` or `Api.renderComponent`, because the core language has no `hydratable` call, so this is a model next to the render machine, not part of it ([[ref:sec-annex-d-ssr-hydser-not-proved]]). Over every list of calls, for any `Ser`:

- `srvRun_tableOK`, `srvRun_length`: the table stays one that `hydratableSrv` builds, with one outcome per call.
- `srvRun_entry`, `srvRun_keeps` ([[ref:api.hydratable.server.value]], [[ref:api.hydratable.server.same-key]]): the final table has, for the key of each call that returned a value `v`, an entry whose value is `v`, and entries are never replaced:

  ```lean
  theorem srvRun_entry : ∀ (t : Table V S) (cs : List (Call V E)) (i : Nat) (c : Call V E)
      (v : V) (t' : Table V S) (cl : Bool),
      cs[i]? = some c → (srvRun Z dev t cs).1[i]? = some (.ok v t' cl) →
      ∃ e, Table.find (srvRun Z dev t cs).2 c.key = some e ∧ e.value = v
  ```

- `render_hydrate_calls` ([[ref:api.hydratable.client.transferred]]): a client that makes calls with the same keys, during hydration with the script of the server's final table, gets for each call that returned `v` on the server a value that serializes as `v`, without calling `fn`.
- `render_hydrate_hser` (`HydTableSer.lean`; [[ref:api.hydratable.client.transferred]], [[ref:api.hydratable.server.promise]], [[ref:sec-serializehydratables]] step 5): the same with `hser`, through the HTML of the script element (written by `scriptElem`, serialized by `serList`, parsed by `parseHtml`, executed by `run`), and with the exact value: the client gets `settled v`. `hydratableSrv` compares serializations, so the theorem takes a decidable equality on `SV N B`; every instance agrees with `=`, and one exists (`Classical.decEq`):

  ```lean
  theorem render_hydrate_hser (hO : O.Lawful) (hB : BO.Lawful) (dev : Bool) (nonce : Str) (hash : Bool)
      (hn : ∀ c ∈ nonce, c ≠ '\x00') (cs cs' : List (Call (JV N B) E))
      (hkeys : cs'.map Call.key = cs.map Call.key) (i : Nat) (c : Call (JV N B) E) (v : JV N B)
      (t' : Table (JV N B) (SV N B)) (cl : Bool) (hc : cs[i]? = some c)
      (ho : (srvRun (hser O BO) dev [] cs).1[i]? = some (.ok v t' cl)) :
      (cliRun (hser O BO) dev ((hser O BO).run (scriptOfParsed (parseHtml (serList
          [scriptElem (L := Unit) (hser O BO) nonce hash (srvRun (hser O BO) dev [] cs).2]) :
          List (DNode Unit)))) cs')[i]? = some (.ok (settled v) false [])
  ```

- `srvRun_missing`, `render_hydrate_missing` ([[ref:api.hydratable.client.missing-dev]], [[ref:api.hydratable.client.missing-prod]]): a key for which no server call returned a value is not in the table, and the client gets `missingRequired` in development mode, or calls `fn` with the warning `hydratable_missing_but_expected` in production mode.

`srvRun` continues after a call whose outcome is clobbering (`cl = true`) and after calls whose values would make SerializeHydratables fail, so these theorems also cover runs of calls that end in a failed render, which never hydrate. That makes them more general than needed, not wrong.

### Generated tests {#sec-annex-d-ssr-hydser-tests}

`tools/lean-ssr-hydser-run.lean` reads a value in prefix form and computes, with `hser` and the identity oracles on texts, whether `ser` succeeds, whether every promise is fulfilled with a serializable value, the value that the client receives as in `transfer_hser`, and the text of the parsed script element that `run` reads. `node tools/gen-lean-ssr-hydser-tests.js` first checks the model's text against ECMAScript: for every drawn value whose category is `value` (284 for seed 1, not only the 16 that become tests), it executes the text as a classic script with node's `vm.runInThisContext`, and checks that the result is one entry `["v", x]` whose value `x`, with its promises awaited, is the model's value, and that the text has no `</script` or `<!--`. It then writes `tests/suite/90-formal-ssr-hydser/` (seed 1, 26 tests; registered in `tools/check-lean-tests.js` as `ssr-hydser`):

- `value-NNN` (16, server and hydrate modes, each in a worker of its own because the test runs the head script, whose global state is implementation-defined, Annex E): a component calls `hydratable('v', fn)` with a random nested value (promises, Maps, Sets, Dates, RegExps, URLs, `-0`, `NaN`, `Infinity`, BigInts, and Strings with `</script>`, `<!--`, quotes, U+0000, U+2028 and astral characters). In server mode the test checks the raw head: after inter-element white space it starts with a `script` element, the text up to the first `</script` (ASCII case-insensitive) has no `<!--`, and that `</script` is the end tag of the element, with nothing after it ([[ref:api.hydratable.server.script]], [[ref:api.hydratable.server.escape]]). In hydrate mode the test checks that the script is the first element of the parsed head, runs it, hydrates in production mode and compares the value on the client with the model's: `fn` is not called on the client ([[ref:api.hydratable.client.transferred]], [[ref:api.hydratable.server.promise]]).
- `unser-NNN` (5): a value with a symbol, a function or a class instance outside promises makes `hydratable` throw ([[ref:api.hydratable.server.unserializable]]).
- `fail-NNN` (5): a rejected promise, or one fulfilled with an unserializable value, fails the render with `hydratable_serialization_failed` ([[ref:api.hydratable.server.rejected]], [[ref:api.hydratable.server.unserializable-promise]]).

All 26 pass against `svelte` 5.59.2, and so do seeds 2 and 3 with `--count 30` (100 tests; the generator checked the model's text for 564 and 1018 drawn values).

### Findings {#sec-annex-d-ssr-hydser-findings}

[[ref:sec-hydratable-serialize]] defines serializable values as those that devalue `uneval` serializes, adds a list of them, says that instances of other classes are not serializable, and that equal serializations reconstruct "the same keys and entries". devalue 6.0.4, which `svelte` 5.59.2 calls directly (`devalue.uneval(entry.value, replacer)` in `src/internal/server/hydratable.js`), showed three problems with the clause, which was corrected after these findings (it now lists the wrapped primitives, `URLSearchParams` and `ArrayBuffer`, excludes `__proto__` and symbol keys, and says that other own properties of arrays, `Map`, `Set` and `Date` are not part of the serialization):

- **Contradiction.** Extra own properties of arrays, `Map`, `Set` and `Date` are dropped without an error: `{ a: Object.assign([1], { foo: 2 }), m: Object.assign(new Map([[1, 2]]), { bar: 3 }) }` is written `{a:[1],m:new Map([[1,2]])}`, and the hydrating client gets `a.foo === undefined` (checked with a probe test against 5.59.2). `Object.assign(new Date(0), { x: 1 })` is written `new Date(0)` and an extra property of a `Set` is dropped likewise. So the reconstructed value does not have the same keys.
- **Internal inconsistency.** Instances of `Number`, `String`, `Boolean`, `URLSearchParams`, `ArrayBuffer` and the typed arrays (`BigInt64Array` included) are serialized: `hydratable('v', () => [Object(1), Object('s'), new URLSearchParams('a=1')])` returns on the server instead of throwing. By the normative definition ("those that devalue `uneval` serializes") they are serializable, which conflicts with the clause's own list and with "instances of other classes are not serializable".
- **Omission, not a defect.** A plain object with an own `__proto__` key ("Cannot stringify objects with __proto__ keys") or with symbol keys ("Cannot stringify POJOs with symbolic keys") throws in devalue. Since serializability is defined by devalue, this is consistent with the clause; the clause could mention it.

The model follows the clause's earlier list: its values have no extra properties on arrays and classes, and objects that wrap a primitive, `URLSearchParams` and `ArrayBuffer` are instances of other classes there, not serializable (so the model and the corrected clause disagree on them; the generated tests avoid these cases).

A smaller observation on [[ref:api.hydratable.server.script]]: the head of `svelte` 5.59.2 starts with white space before the `script` element (`"\n\t\t<script>…"`). The tests accept inter-element white space before the element, and the requirement now says that it may precede the element.

### Not proved, and simplifications {#sec-annex-d-ssr-hydser-not-proved}

- **Values.** Trees only: no repeated or cyclic references. No typed arrays, `ArrayBuffer`, `URLSearchParams`, objects that wrap a primitive (the model does not serialize them, unlike [[ref:sec-hydratable-serialize]]), sparse arrays, objects with a null prototype, or extra properties of arrays and class instances. Object keys keep their insertion order, where ECMAScript orders integer keys first. `Set` and `Map` entries are given distinct and without -0, which ECMAScript normalizes and deduplicates. A promise fulfilled with a promise, impossible in ECMAScript, is a value of the model. The Date time value is not clipped (TimeClip).
- **Oracles.** The Number and BigInt texts are oracle parameters with the laws of ECMA-262. `run` reads the model's own text back; that it agrees with the execution of that text by ECMAScript is not proved, and is checked by the test generator (node's `vm.runInThisContext`) on the values it draws, not by the generated tests, which run `svelte` and so devalue's text. The text is not devalue's: the theorems hold for any encoding that satisfies `Ser.Lawful`, and `hser` shows one exists for the values above.
- **The table.** The core language still has no `hydratable` call, so the calls of a render are given as a list in render order. They are not produced by `sRender` or `Api.renderComponent`, `core_render_hydratables` still takes the table as given, and the hydratable table of a render of the core language remains "Only tested" in the coverage table. `srvRun` continues after a clobbering call and after values that make SerializeHydratables fail. Asynchronous calls interleaved across awaits, and the isolation of concurrent renders ([[ref:api.hydratable.server.isolation]]), are not modelled.

## The integration theorems under the specification's markers {#sec-annex-d-ssr-rows1822-spec}

The theorems of [[ref:sec-annex-d-ssr-int]] assume `Markers.OK`, which the reference's marker texts do not satisfy (`refMarkers_not_ok`). `SvelteSSR/Rows1822SpecInt.lean` proves them again for any `Markers.Spec` ([[ref:sec-annex-d-ssr-ext-markers]]), with the claim lemmas of `SvelteSSR.SpecM`, and for the reference's texts (`refMarkers`). `SvelteSSR/Rows1822RefClose.lean` gives a failed boundary the reference's placement of its markers, the closing one included. `SvelteSSR/AxiomsRows1822.lean` checks with `#guard_msgs` that each of the 12 theorems depends only on `propext`, `Classical.choice` and `Quot.sound`.

- `ssr_hydrate_failed`, `failedMarker_clean`, `ssr_parse_hydrate_failed`: those of [[ref:sec-annex-d-ssr-int-failed]] with `M.Spec` in place of `M.OK`. The proof of hydration claims the failed snippet with `SpecM.claimList_all`, which needs only that the opening markers of a boundary and of its `failed` snippet differ ([[ref:svelte-boundary.hydrate.failed]]).
- `ssr_hydrate_hoisted`, `hydrateAsync_resolved`, `core_render_hydrate`: those of [[ref:sec-annex-d-ssr-int-head]] and [[ref:sec-annex-d-ssr-int-root]] with `M.Spec`. Each is `SpecM.ssr_hydrate_all` applied to the hoisted program, to the awaited context, or to the body of `render`, so these are corollaries, not new proofs.
- `ref_ssr_hydrate_all` ([[ref:sec-hydration-markers]], [[ref:api.hydrate.adopt]]): `SpecM.ssr_hydrate_all` with `refMarkers` (`refMarkers_spec`), an instantiation for any fragment of the core language that renders without a failed boundary.
- `ref_parse_hydrate_failed` ([[ref:svelte-boundary.server.failed]], [[ref:svelte-boundary.server.failed-serialization]], [[ref:svelte-boundary.hydrate.failed]], [[ref:svelte-boundary.hydrate.failed-onerror]]): the end-to-end theorem of a failed boundary with the reference's text and placement of its opening marker. The parsed server output starts with one comment whose data is `[?` followed by the escaped JSON text of the value, as the reference writes `<!--[?${escaped}-->` (`#serialize_failed_boundary` in `packages/svelte/src/internal/server/renderer.js`), then the nodes of the failed snippet and the end markers. Hydration reads the value from that comment, claims every server node with attribute repairs only, and queues `onerror` once with the value:

  ```lean
  theorem ref_parse_hydrate_failed (tx : Tx V) (htx : tx.Lawful) (P : Prog) (S : SCtx V)
      (g n : Nat) (p : List Nat) (sc : Scope V) (sid : Nat)
      (cs cs' : List RNode) (onerror : Bool) (e e' val : V) (tf : V → R V V) (d : SnipDef)
      (s s' : Scope V) (c : List (DNode (Lis V))) (t : Str) (ci : List (Inst V))
      (post : List (DNode (Lis V)))
      (hc : (do let s ← fragScope S.srv sc cs; sList (L := Lis V) P S refMarkers (sRender P S refMarkers n) s cs) =
        .error (.js e))
      (htf : S.transformError = some tf) (he : tf e = .ok e') (hd : P.snip sid = some d)
      (hs : snippetScope S.srv sc d [e', S.noop] = .ok s) (hcall : sRender P S refMarkers n s d.body = .ok c)
      (ht : tx.stringify e' = some t) (hv : tx.parse t = some val)
      (hs' : snippetScope S.srv sc d [val, S.srv.reset] = .ok s')
      (hsame : sRender P S refMarkers n s' d.body = .ok c)
      (hci : mount P S.srv g n (1 :: p) s' d.body = .ok ci)
      (hh : Inst.healthyL ci = true) (hf : noFailedL refMarkers c = true)
      (hts : Inst.tsepL refMarkers ci = true)
      (hwf : wfList .html (dStripL c ++ .comment [] :: .comment [']'] :: post) = true) :
      ∃ out, srvBoundaryTx tx P S refMarkers (sRender P S refMarkers n) sc (some sid) cs = .ok out ∧
        parseHtml (serList (dStripL out ++ post)) =
          .comment (['[', '?'] ++ escJ t) :: (dStripL c ++ .comment [] :: .comment [']'] :: post) ∧
        ∃ hyd log,
          hydrateBoundary tx P S refMarkers g n p sc (some sid) cs' onerror
              (parseHtml (serList (dStripL out ++ post))) =
            .ok (.boundary (some val) ci,
              (.comment (['[', '?'] ++ escJ t) :: hyd ++ [.comment [], .comment [']']],
                post, .claim :: log ++ [.claim, .claim]),
              if onerror then [.onerror val S.srv.reset] else []) ∧
          ARel3 RepairedFrom (stripList hyd) (stripList (dStripL c)) (dStripL (domOfL (Inst.viewL ci))) ∧
          log.all HAction.adoptingOrAttr = true
  ```

  `ref_parse_hydrate_failed` is `ssr_parse_hydrate_failed` with `refMarkers`; like the model of [[ref:sec-annex-d-ssr-int-failed]], it writes the empty item comment before the end marker of a failed boundary, which the reference does not write.
- `srvBoundaryRef_failed`, `ssr_hydrate_failed_close`, `ssr_parse_hydrate_failed_close` and `ref_parse_hydrate_failed_close` (`Rows1822RefClose.lean`; [[ref:svelte-boundary.server.failed]], [[ref:svelte-boundary.server.failed-serialization]], [[ref:svelte-boundary.hydrate.failed]], [[ref:svelte-boundary.hydrate.failed-onerror]], [[ref:ssr.output.markers]]): the same theorems for `srvBoundaryRef` and `hydrateBoundaryRef`, which are `srvBoundaryTx` and `hydrateBoundary` with the reference's placement of the markers of a failed boundary: the server writes `<!--[?${escaped}-->`, the output of the `failed` snippet and `<!--]-->`, as the reference does (it pushes the end marker right after the snippet's output; with `svelte` 5.59.2, `render` of `<svelte:boundary>` whose content throws, with a `failed` snippet `<b>{e.m}</b>` and a `transformError` that returns `{ m: '<a>' }`, gives `<!--[?{"m":"\u003ca\u003e"}--><b>&lt;a></b><!--]-->` inside the root markers), and hydration claims the snippet's nodes and then the end marker. With `refMarkers`, the parsed server output is the failed marker, the snippet's nodes, the comment `]` and `post`, and hydration reads the value, claims every server node with attribute repairs only, and queues `onerror` once. The content branch of a boundary keeps the model's placement.

The original theorems of [[ref:sec-annex-d-ssr-int]] follow from these through `Markers.OK.spec`; their modules are unchanged.

### Generated tests {#sec-annex-d-ssr-rows1822-spec-tests}

None. The new theorems change the marker conditions, and the texts of the markers are implementation-defined ([[ref:ssr.output.markers]]), so they give no new observable expectation. The observable behavior of a failed boundary (the parsed output is the failed snippet, `onerror` is called once with the JSON round trip of the value) is tested by `failed-NNN` of [[ref:sec-annex-d-ssr-int-tests]].

### Not proved, and simplifications {#sec-annex-d-ssr-rows1822-spec-not-proved}

- `ssr_hydrate_failed` and `ref_parse_hydrate_failed` still assume that the failed snippet renders the same with the server's value and with the parsed one (`hsame`).
- `srvBoundaryTx` and `hydrateBoundary` are still not cases of `sRender` and `hydrate`, and the failed boundary is still at the start of the parsed nodes, not inside a page. `ref_ssr_hydrate_all` covers fragments without a failed boundary (`noFailedL`).
- `refMarkers` gives the reference's texts, and `ref_parse_hydrate_failed_close` the reference's placement of the markers of a failed boundary (the failed marker and the end marker right after the snippet). `ref_parse_hydrate_failed`, like [[ref:sec-annex-d-ssr-int-failed]], keeps the model's empty comment before the end marker. The placement of the other markers (a boundary that renders its content, the other blocks), the separators of `#each` items and the root marker are still the model's.
- Still not done: the hydratable table of a render of the core language (the core language has no `hydratable` call); `ceHydrate` inside `hydrate`; the client's async work while hydration runs; later updates beyond attributes and `{@html}`; that the client mounts the hoisted program is still assumed.

## Hydration on the node store, followed by every update {#sec-annex-d-ssr-rows1822-store}

`SvelteSSR.hydrate` claims and repairs nodes in a list model without identities, and the later updates of [[ref:sec-annex-d-ssr-ext-update]] cover attributes and `{@html}`, with the DOM after an update computed from the advanced state (`realize`). The node store of `SvelteElements` ([[ref:sec-annex-d-elements-rblocks]]) has identities and derives from the client model the program of every update, but only after a mount; its hydration programs are hand-written ([[ref:sec-annex-d-elements-rext-store]]). `SvelteSSR/Rows1822Claim.lean` defines the claim of the server's nodes as a program of the renderer on that store, and `SvelteSSR/Rows1822Store.lean` makes hydration that program followed by the listeners, derived from the client's template, with the update programs of the client model after it. `SvelteSSR/Rows1822HydRun.lean` characterizes the renders that fail at a clobbering call of `hydratable`. `SvelteSSR/AxiomsRows1822Store.lean` has a `#guard_msgs` for each of the 54 theorems of the three files, all with the standard axioms only.

### Definitions {#sec-annex-d-ssr-rows1822-store-defs}

- `ClaimI os ts`: the server's template `os` is claimed by the client's template `ts` (templates `INode` of [[ref:sec-annex-d-elements-rblocks-defs]]), by position ([[ref:sec-hydrateroot]] step 2.b): in document order, each client text that is not empty has a server text, each client element a server element of the same name without event attributes ([[ref:event.server.omitted]]), whose children the client's children claim; texts and attributes may differ; a client text that is empty has no server node ([[ref:markup.expression-tag.server]]). The identities of the server's nodes are not used.
- `hydL p S ts` (the claim): for each client node in order, an empty text is created and inserted before the cursor, the next server node in `S`; any other node claims the node at the cursor, which is not moved, and the cursor moves past it. A claimed text gets `setText` when its text differs ([[ref:hydrate.text.repair]]). A claimed element gets `hAttrProg`: `setAttribute` for each client attribute except `src`, `srcset` and the `href` of `link` (`keepsK`, the predicate `keepsServerValue` of `SvelteSSR.hydrate`), then `removeAttribute` for each server attribute that the client does not render and that is not one of those; it makes no call at all on those three ([[ref:hydrate.attribute.repair]], [[ref:attr.runtime.hydration-src]]). `rL` is the resulting layout: the server's store nodes with the client's identities, texts, event attributes and children, and the attributes `hA` (the server's value for the kept names, the client's for the others).
- `hydProg p S news`: `hydL`, then `lisPL`, `addEventListener` for each event attribute of the resulting layout ([[ref:api.hydrate.interactive]]).
- `hydRun p srvT first rest`: the server's template `srvT` loaded into the target (the mount program of that template, as the browser builds the nodes of the server's HTML), then `hydProg` to the template of the instances `first` that hydration creates, then the update program of each template of `rest`.
- `Hydrated st regs st' regs' S news R`, what hydration leaves from the store `st` with the listeners `regs`: `R` equal to `news` up to the kept attributes (`KEqL`: the same identities, texts, names, event attributes and nesting, and every other attribute with the client's value); the nodes of `R` that the server writes are, in document order, the store nodes of `S` (`wPosL R = posL S`: every server node adopted in place and in order); every other node of `R` an empty text of `news` at a store node that did not exist in `st`; the kept attributes of every server element with their value in `st` (`KeptA`); the registered listeners `regs` followed by those of the event attributes of `R`.
- `sOfInstL is`: the server's template of the instances `is`: their elements with their attributes and no listeners, their texts without the empty ones. `claim_sOfL`: `ClaimI (sOfInstL is) (iOfInstL is)`.
- `srvRunR`: the calls of `hydratable` of a render as `srvRun` of [[ref:sec-annex-d-ssr-hydser-table]], except that a clobbering call makes the render fail. `firstSer cs k`: the serialization of the value of the first call with key `k` in `cs` whose value serializes.

### Theorems {#sec-annex-d-ssr-rows1822-store-theorems}

- `hydL_ref` ([[ref:sec-hydrateroot]], [[ref:api.hydrate.adopt]], [[ref:hydrate.text.repair]], [[ref:hydrate.attribute.repair]], [[ref:attr.runtime.hydration-src]]): on the reference store, when the children of `p` are other nodes followed by the server's nodes `S`, which the store lays out, and the client's template claims `S`, the claim runs to its continuation with the conclusions of `Hydrated` for the store, the children of `p` being the other nodes followed by the new layout, and every other existing node unchanged. `hAttrProg_ref` and `getAttr_hA` give the value of each attribute of a claimed element: the server's for `src`, `srcset` and `link href`, the client's for every other name.
- `hydL_listenerCalls`, `hydL_attrCalls`: the claim makes no listener call, and each of its `setAttribute` and `removeAttribute` calls is on a server element and on a name that hydration does not keep ([[ref:attr.runtime.hydration-src]]: such a value is not re-applied, even to the same value).
- `hydrate_store` ([[ref:sec-hydrateroot]], [[ref:api.hydrate.adopt]], [[ref:api.hydrate.interactive]], [[ref:hydrate.text.repair]], [[ref:hydrate.attribute.repair]], [[ref:attr.runtime.hydration-src]]):

  ```lean
  theorem hydrate_store (p : Nat) (S : List PN) (news : List INode) (base len : Nat)
      (k : Nat → XProg String E) (B : XRef String) (τ : List (Out String E)) (rp : Rec Nat String)
      (pre : List Nat) (hI : Inv B.1 p rp pre base len S) (hc : ClaimI (iOfL S) news) :
      ∃ (B' : XRef String), execRefX (hydProg p S news len k) B len
          (List.replicate (regsPL (rL S news len).1).length .ok ++ τ) =
          execRefX (k (rL S news len).2) B' (rL S news len).2 τ ∧
        Inv B'.1 p rp pre base (rL S news len).2 (rL S news len).1 ∧
        (∀ y, y < base → y ≠ p → B'.1 y = B.1 y) ∧
        Hydrated B.1 B.2 B'.1 B'.2 S news (rL S news len).1 ∧
        (∀ q ∈ idPosL (rL S news len).1, q.2 ∉ posL S → len ≤ q.2) ∧
        listenerCalls (hydL p S news len (fun _ => (.done : XProg String E))) = [] ∧
        ∀ c ∈ attrCalls (hydL p S news len (fun _ => (.done : XProg String E))),
          ∃ n, (c.1, n) ∈ elemsPL S ∧ keepsK n c.2 = false
  ```

  The invariant `Inv` of [[ref:sec-annex-d-elements-rblocks-theorems]] makes the store show the layout, so with `KEqL` the store shows the client's texts and attributes except `src`, `srcset` and `link href`, which `KeptA` keeps at the server's value; the registered listeners are exactly those before hydration followed by the client's (`regs_eq`).
- `hydrate_run_store` ([[ref:api.hydrate.interactive]], [[ref:if.update.switch]], [[ref:key.change]], [[ref:each.keyed.insert]], [[ref:each.keyed.remove]], [[ref:each.fallback]], [[ref:attr.runtime.update]], [[ref:markup.expression-tag.update]]): for every run of the client model that starts with the instances that hydration creates (`CRun`: then any updates of increasing generations, in any scopes) and any server template that the client's template claims, the program `hydRun` passes through the store `B0` with the server's nodes (with `Inv`), the store `Bh` after hydration (with `Inv` and `Hydrated B0 Bh`), and ends with the invariant for a layout `pns` of the last instances: `KEqL (iOfL pns)` of their template, and equal to it once an update ran (`ups ≠ []`), with the target showing `pns` and, once an update ran, the client model's DOM of the last instances, up to the order of attributes.
- `hydrate_run_update_keeps` ([[ref:api.hydrate.adopt]], [[ref:each.keyed.reuse]], [[ref:each.unkeyed.positional]], [[ref:if.update.same-branch]], [[ref:key.same]]): for such a run followed by an update of a greater generation, with SameValueZero of the oracle symmetric and transitive, every node that the client model keeps keeps its store node, and every node it creates has a store node that did not exist; when the update is the first one after hydration, the layout before it is the one that hydration left, and each of its nodes is at the store node of a server node or is an empty text of the client at a store node created after the server's nodes. `upd_keeps_k` is `upd_keeps` of [[ref:sec-annex-d-elements-rblocks-theorems]] for a layout equal to the instances up to the kept attributes (`matchL_keq`: which nodes an update keeps does not depend on attributes).
- `shD_srvOf`, `shD_srvOfL`: without markers, `{@html}` content and empty texts, the server output `srvOf` of an instance has the texts, element names and nesting of `sOfInst`.
- `ssr_hydrate_store` ([[ref:sec-ssr]], [[ref:sec-hydrate]], [[ref:api.hydrate.adopt]], [[ref:api.hydrate.interactive]]): for an admissible fragment that the client instantiates in the server's context as `is`, `ssr_hydrate` of [[ref:sec-annex-d-ssr-theorems]] (the parsed server output is hydrated by `hydrate` to `is`, adopting every node), the shape of the server output of `is` is that of `sOfInstL is`, and every run of the client model from `is` gives, through `hydRun` from `sOfInstL is`, `Hydrated` after hydration and a store that shows the last instances. The three parts are about the same instances `is`; the store does not run `SvelteSSR.hydrate` itself.
- `srvRunR_none_iff`, `render_fails_iff` ([[ref:api.hydratable.server.clobbering]], [[ref:api.hydratable.server.clobbering-equal]], [[ref:api.hydratable.server.unserializable]]): stated over the calls and their values, not over the outcomes of the model: the calls `cs` of a render fail exactly in development mode and when some call returns a value whose serialization differs from `firstSer` of the calls before it for its key; a call that throws, or whose value does not serialize, neither registers nor fails the render. `srvRunR_some`: a render that does not fail runs its calls as `srvRun`. `render_hydrate_ref`: for such a render, the hydrating client gets `settled v` at the position of every call that returned `v` (`render_hydrate_hser` of [[ref:sec-annex-d-ssr-hydser-table]]). `srvRunR_isSome` and `srvRunR_prod` are lemmas about the definition.

### Generated tests {#sec-annex-d-ssr-rows1822-store-tests}

`tools/lean-ssr-rows1822-run.lean` reads the input of `tools/lean-elements-blocks-run.lean` (states of a variable `s` and a fragment with texts, elements, `#if`, `#each` with a fallback, keyed `#each` and `#key`), or, after `R`, also a value of a second variable `w` for the server and one for each state of the client, and event attributes `onx={h}`. It instantiates the fragment with `SvelteRender.mount` and the tiny oracle in the server's and the client's first scope, loads `sOfInstL` of the server's instances into an empty fragment of the array store (`execA`, `execA_sound`), runs `hydProg` derived from the client's instances, then `updL` for each later state computed by `SvelteRender.update`, and prints the server's tree, the store's tree and the client model's tree for each step, for each text and element node the index of the same store node among the server's nodes (hydration) or the previous step's (updates), and after hydration the number of listeners that `regsPL` registers on each node. `node tools/gen-lean-ssr-rows1822-tests.js` checks the theorems on these values and writes `tests/suite/90-formal-ssr-rows-18-22/` (seed 1, registered in `tools/check-lean-tests.js` as `ssr-rows-18-22`). The element and attribute names are lower-case HTML names, and cases whose trees have an empty text are left out.

- `hyd-NNN` (12 tests, client and hydrate modes): the server and the client render the same values. The test hydrates the server output (in client mode it mounts it), compares the DOM without comments with the model's tree, and in hydrate mode checks that every element ([[ref:api.hydrate.adopt]]) and every nonempty text node ([[ref:sec-hydrateroot]] step 2.b) is the server's node, which the instance script captured before hydration. It then sets `s` three times and compares, after each step, the tree and the identity of every node ([[ref:api.hydrate.interactive]] and the block requirements that the steps exercise).
- `rep-NNN` (12 tests, hydrate mode): `w` is used only by texts and attribute values, among them `src` and `srcset` on any element and `href` on `link`, so the shapes agree and the values differ. The test copies the server's HTML (rendered with the server's `w`), checks its tree, captures its nodes, and hydrates the copy with the client's `w`: the tree is the model's, with the client's texts and attributes except `src`, `srcset` and `link href`, which have the server's value ([[ref:hydrate.text.repair]], [[ref:hydrate.attribute.repair]], [[ref:attr.runtime.hydration-src]]); every node is the server's; dispatching a non-bubbling `x` event on each element calls `h` as many times as the model registers listeners on it ([[ref:api.hydrate.interactive]]). It then sets `s` and a new `w` three times and compares the trees and identities. A new `w` at each update makes every element whose attributes use `w` run its update, so that the kept attributes get the client's value as in the model (see below). Fragments that hit the two `svelte` defects of [[ref:sec-annex-d-ssr-rows1822-store-findings]] are left out of `rep-NNN`.

All 24 pass against `svelte` 5.59.2 (36 runs). Seeds 2 to 6 with `--count 0 --rep-count 25` (125 `rep` tests) pass too. Seeds 2 to 7 of `hyd-NNN` with `--count 40` find the two `svelte` defects below.

### Findings {#sec-annex-d-ssr-rows1822-store-findings}

- **A text node that hydration replaces.** For an element whose content is one text sequence whose value the compiler computes (expression tags with constant values, such as `<em>{"p"}</em>` or `<em>{"p"}x</em>`, or a `$state` that is never reassigned), the client code of `svelte` 5.59.2 sets `textContent` (`em.textContent = 'p'`). During hydration this removes the server's text node and creates a new one instead of claiming it, as step 2.b of HydrateRoot ([[ref:sec-hydrateroot]]) requires for every node that the client would create. With the instance script capturing the nodes of the target before hydration, `<em>{"p"}</em>` hydrates to `<em>p</em>` whose text node is not the server's. The text is equal, so only the identity of the node is observable. 57 of the 240 `hyd` tests of seeds 2 to 7 fail this way in hydrate mode, always for such a text (the code is in `RegularElement.js` of the client transform, `use_text_content`, at commit b3d8f3e68, lines 362 to 382; it applies to every element whose children are texts and expression tags without state, `await` or blockers). No upstream issue was found. [[ref:api.hydrate.adopt]] speaks of elements only; the specification now leaves the identity of such text nodes implementation-defined ([[ref:sec-hydration-repairs]], Annex E), and the generator leaves these programs out.
- **`#each` with an empty else fragment.** 11 runs (client and hydrate modes) of the `hyd` tests of seeds 2 to 7 fail with `TypeError: Cannot read properties of null (reading 'start')` in `move` of `each.js` when the list of an `#each` whose else fragment is empty becomes non-empty: sveltejs/svelte#19307 ([[ref:sec-annex-f-each-empty-else]]), as found in [[ref:sec-annex-d-elements-rblocks-tests]], here also after hydration. The issue was closed on 2026-12-03 by sveltejs/svelte#19321 ("fix: omit empty each fallback callbacks"), which is not in 5.59.2.

### Not proved, and simplifications {#sec-annex-d-ssr-rows1822-store-not-proved}

- **The store.** As in [[ref:sec-annex-d-elements-rblocks-not-proved]]: no markers, no `{@html}` content, the attributes of the client model's `EData.attrs` as Strings (not `class` and `style`, which `dAttrs` adds on the server), special elements as elements of the template, and the tree compared up to the order of attributes. The claim moves no node; the update programs after it insert every kept node again, as in [[ref:sec-annex-d-elements-rblocks-not-proved]].
- **The claim.** It is by position and by kind, but the store has no markers, so a text that is empty on one side only (which the reference tells apart with its markers) is excluded by `ClaimI`, and a mismatch is not modelled: the program stops, and mismatches and recovery stay in the list model of `SvelteSSR.hydrate`. `ClaimI` is a hypothesis of `hydrate_store` and `hydrate_run_store`; `claim_sOfL` proves it for the server's template of the same instances. A claimed text and the non-kept attributes are set only when the text differs and for every client attribute, while the reference sets an attribute only when its value differs; whether an unchanged value is set again is implementation-defined for custom renderers ([[ref:sec-custom-renderer-attributes]]).
- **Server attributes that the client does not render.** The claim removes them, except `src`, `srcset` and `link href`. For an attribute whose client value is nullish this is what [[ref:hydrate.attribute.repair]] requires; for one that the client does not render at all, removal is implementation-defined and the reference keeps it ([[ref:sec-hydration-repairs]]). The client model's `EData.attrs` leaves nullish values out, so the model cannot tell the two cases apart and takes removal for both, like `repairAttrs` of `SvelteSSR.hydrate`.
- **Kept attributes after hydration.** An update program sets every attribute of every kept element, so the first update after hydration gives `src`, `srcset` and `link href` the client's value even when no dependency of the element changed. In the reference the server's value stays until the element's render effect runs again, and whether that run applies an unchanged client value is implementation-defined (Annex E, [[ref:attr.runtime.hydration-src]] note); the model's update runs every render effect.
- **The server's nodes.** They are loaded by the mount program of the server's template, not by a model of the HTML parser on the store. `shD_srvOf` relates that template to `srvOf` by texts, element names and nesting only, not by attributes, and to the server output before the special elements are removed from the body (`dStripL`). `ssr_hydrate_store` states `ssr_hydrate` and the store theorems for the same instances, without running one inside the other.
- **Identity over several updates.** `hydrate_run_update_keeps` relates the last update to the layout before it, and the first update after hydration to the server's nodes; the identity of a node across several updates follows step by step, not as one statement.
- **Hydratable values.** `srvRunR_none_iff` is over any list of calls in render order: the core language of `SvelteRender` has no `hydratable` call, so no render of a fragment produces the list (adding one changes `SvelteRender.RNode`). A call that throws for another reason than clobbering lets the run go on (the component may catch the exception; when it does not, the render fails anyway).
- **Not done** in this part: the hydratable table of a render of the core language; `hsame` and `srvBoundaryTx` and `hydrateBoundary` as cases of `sRender` and `hydrate`; the reference's placement of the other markers; attribute values related to each element's own list; the assumption that the client mounts the hoisted program; the client's async work while hydration runs; `ceHydrate` inside `hydrate`; custom element data on the store.

## Exports objects, options of hydrate, misuse of the class API {#sec-annex-d-ssr-pkg-18-06}

`Pkg18SsrHydration06.lean`, `Pkg18SsrHydration06Proofs.lean`, `Pkg18SsrHydration06Audit.lean`, `Pkg18SsrHydration06Examples.lean`, `Pkg18SsrHydration06Command.lean`.

**Definitions.** A component has compile options (`Fl`: development mode, `componentApi: 4`), exported state variables, an instance script (`Stm`: `setContext`, a `throw` at given attempts, `new C()`) and a template (`Tm`: text, elements, component elements with props and `bind:this`, boundaries). `inst` instantiates it both for `mount` (no cursor: nodes are created) and for `hydrate` (a cursor: nodes are claimed). `mkObj` makes the instance exports object. `mountApp` is `mount`; `hydrate` is `Api.hydrateApi` over HydrateRoot (`hydrateRoot`) and `mountApp`. `settle` runs the boundary tasks with `Comp.bHandle` and the option `transformError`. `readP` and `setP` are the reads and assignments of exports, `refs` the variables of `bind:this`. `construct` is `new C(options)` outside any component.

**Theorems.**

- `returns_live`, `ret_init`, `ret_read`, `ret_set`: [[ref:api.hydrate.returns]].
- `hydrate_as_mount`, `hydrate_error_as_mount`, `recover_as_mount`, `ret_prop`, `ret_ctx`, `hydrate_boundary_error`, `hydrate_boundary`, `hydrate_boundary_steps`, `settle_events`: [[ref:api.hydrate.options]].
- `checkTarget_iff`, `runScript_new`, `new_mount`, `new_hydrate`, `new_only`, `new_only_hydrate`, `inst_new`, `new_in_boundary`, `construct_throws`, `construct_v4`: [[ref:api.misuse.new]].
- `legacy_methods`, `legacy_methods_refs`, `legacy_methods_iff`: [[ref:api.misuse.legacy-methods]].

**Simplifications.** The template has no blocks other than boundaries, no snippets passed as props and no `bind:` to exports; a prop is read, not assigned. An error that `transformError` throws is recorded as a step (`propagated`) and does not reach the outer boundary. An error happens in an instance script and depends only on the attempt. `new C()` that does not throw has no effect. The identities of the nodes of a failed attempt are not reused.

**Command.** `hydrate-api` mounts or hydrates a component given as JSON, or calls it with `new` (the target holds the model's server output), and gives the exports objects, the DOM, the calls of `onerror` and `failed`, and the DOM after assignments. `tools/lean-packages/18-ssr-hydration-06.js` generates `tests/suite/90-formal-pkg-18-ssr-hydration-06`.

## Options and result of render, the csp option {#sec-annex-d-ssr-pkg-18-01}

`Pkg18SsrHydration01.lean` and `Pkg18SsrHydration01{Digest,Prefix,Restrict,First,Perform,Proofs,Result,Tiny,Command,Examples,Axioms}.lean`.

**Definitions.** A root component (`App`) has declared props (property name, local name, fallback expression), a rest element, an instance script (`Stm`: `const n = e`, `const n = hydratable(key, () => e)`) and a template of the core language. `rootScope` binds the props, each fallback in the scope of the props before it, and `runs`, the number of instances created before, so that two renders can differ. A synchronous render leaves the script at its first `await` expression, and `Host.body` stops it with `await_invalid` only when the template reads a constant of that statement or a later one ([[ref:async.ssr.sync-independent-step]], [[ref:async.ssr.sync-invalid]]). `perform` is `Api.renderComponent` ([[ref:sec-rendercomponent]]) of `runApp`, which renders the template with `ssrTree`, with `Hydratable.hydrOf` as SerializeHydratables. `render` checks the `csp` option and returns a render result (`Session`), which keeps the outcome of a successful synchronous render and that of the first await. `readProp`, `thenCall` and `awaitObj` are the read of a property, `then` and `await`; `steps` runs any sequence of reads and awaits. `Reach` holds of the states that such a sequence reaches; `Indistinguishable` compares the outcomes of all of them. `base64` is RFC 4648, `cspHash` the hash source of a text, `sha256` FIPS 180-4.

**Theorems.**

- `render_props`, `rootScope_receives`, `rootScope_total`: [[ref:api.render.props]]. `read_complete` and `await_complete` are the converse of `read_output` and `await_output`: a root whose props, script and template can be evaluated gives its output. `render_props_default`: [[ref:api.render.props-default]].
- `render_id_prefix_invalid`, `hasDashDash_iff`: [[ref:api.render.id-prefix-invalid]]. `render_csp_invalid`: [[ref:api.render.csp-invalid]].
- `reads_one_result`, `reads_ok`, `read_output`: [[ref:api.render.result]]. `html_alias`: [[ref:api.render.html-alias]].
- `then_settles`, `then_await`, `await_output`: [[ref:api.render.thenable]]. `html_deprecated`: [[ref:api.render.html-deprecated]].
- `sync_mode_await`, `sync_mode_await_any`, `sync_mode_await_no_async`: [[ref:api.render.sync-mode-await]], for a render that starts no asynchronous work (`StartsAsync`). They follow from `ssrTree_ext` and `runApp_ext`: a rendering in which no `await` expression is evaluated does not depend on the mode.
- `csp_nonce`, `csp_nonce_empty`, `csp_hash`, `csp_none`: [[ref:api.hydratable.csp.nonce]], [[ref:api.hydratable.csp.nonce-empty]], [[ref:api.hydratable.csp.hash]], [[ref:api.hydratable.csp.none]]. They speak about the parsed head; `parse_first` shows that parsing gives the script element back whatever follows it.

**Simplifications.** The props object is a list of own data properties. A synchronous read of a component with an `await` expression in the fallback of a prop is not in the model. The identifiers that an expression reads (`Host.refs`) are given by the host. Whether `then` throws or calls its second function when a render fails outside async mode is a parameter (`Host.thenThrows`). `idPrefix` has no effect but its check. The options `context` and `transformError` and `onDestroy` are not in the model. An `await` expression settles with a value that the host gives, and the order of settlement is not modeled. The digest is a parameter of the theorems. The nonce is escaped in the markup; its insertion is implementation-defined (Annex E).

**Command.** `render-api` renders a component given as JSON and gives what each read and each await gives. `tools/lean-packages/18-ssr-hydration-01.js` generates `tests/suite/90-formal-pkg-18-ssr-hydration-01`.

## Server rendering without transition and animate directives {#sec-annex-d-ssr-transitions}

`Pkg13Transitions02.lean` of SvelteSSR. `dropNodes` removes the transition and animate directives from a fragment. `same` shows that each function of the translation to the core language gives the same result for a fragment with and without them; `lowerIn_drop` states it for an input of `ssr`; `server_ignores`, `server_any` and `runSsr_any` give [[ref:transition.server]] for every evaluation of the expressions.

Generated tests of the three parts: `tests/suite/90-formal-pkg-13-transitions-02` (`tools/lean-packages/13-transitions-02.js`).

## Server rendering with effects {#sec-annex-d-ssr-pkg-18-02}

`Pkg18SsrHydration02.lean` and `Pkg18SsrHydration02{Closed,Trace,Props,Single,Rerender,Results,Fresh,Head,Order,HeadOrder,Examples,Command,Axioms}.lean`.

**Definitions.** A component (`Comp`) has declared props with fallbacks and `$bindable`, an instance script (`Stmt`: a state variable, an expression, `setContext`, `onDestroy`, `hydratable`), a template (`Node`, `Frag`, `Brs`: every block, elements with attributes, spreads, `class:` and `style:` directives, `svelte:element`, `{@html}`, `{@const}`, `{@render}`, component elements with props, spreads and `bind:`, boundaries, `svelte:head`, `title`) and an optional injected style sheet. `M` is a computation on the state `St` of a render that keeps the state when it throws; `St` has the variables of modules and instances, the context maps and the component contexts, the `onDestroy` callbacks, the abort signal, the style sheets, the hydratable table and a trace of events `Ev`. `rNode`, `rFrag`, `rBrs` and `rComp` are [[ref:sec-renderinstance]] and [[ref:sec-ssr-construct-output]]; `settle` renders a template again until no binding is assigned ([[ref:sec-server-bind-rerender]]). `render` is [[ref:sec-rendercomponent]], `readKey` and `awaitResult` are the render result ([[ref:sec-render-result]]), and `World` is what outlives a render.

`Closed` and `TClosed` are the inductions over templates and components: a relation between the state before, the events, the end and the state after that satisfies the cases of the primitives holds for every component. `Unhandled v tr` says that `v` is thrown in `tr` and neither handled nor replaced later. `ctxAt` applies the `setContext` calls of an instance and its ancestors to the entries of the root. `occF` lists the expression occurrences of a template. `marks` lists what a template rendering reaches: the expressions that it evaluates, the parts that are templates of their own (each items, snippet bodies, `failed` snippets) and the instances of its component elements; `planF` lists the positions that the values of its block expressions select. `chunks` lists the `svelte:head` elements that were completed, in order. `Rel J` relates a run to the same run after the variables `J` of earlier instances.

**Theorems.**

- `context_visible`, `context_entry`, `ctx_results`: [[ref:api.render.context]]. `context_option_unchanged`, `context_added`: [[ref:api.render.context-copy]].
- `content_throws`, `read_throws`, `await_rejects`, `content_ok`: [[ref:api.render.throw]].
- `render_independent`, `second_render`: [[ref:api.render.independent]].
- `render_callbacks`, `render_runs_callbacks`, `result_callback_throws`: [[ref:ssr.render.ondestroy-before-abort]], [[ref:ssr.render.ondestroy-throw]]. `render_failed_callbacks`, `render_runs_callbacks`: [[ref:ssr.render.ondestroy-throw-failed]].
- `content_single_pass`, `content_counts`, `instance_renders`, `content_evals_rendered`, `planF_sorted`, `planB_first`, `planB_falsy`, `rFrag_out`, `result_fixed`: [[ref:ssr.single-pass]].
- `rComp_rerender`, `settle_spec`: [[ref:ssr.bind.rerender]].
- `head_empty`, `content_styles`: [[ref:ssr.output.head-empty]]. `head_string`, `content_head`, `head_parts`, `head_order`: [[ref:ssr.output.order]].

**Simplifications.** Expressions are a small language (literals, variables, assignments, `push`, concatenation, `throw`, logging, the context functions, `signal.aborted`); an array is a value of one variable. A fragment is the cleaned one: `{@const}` tags and `svelte:head` come first and a `title` last, and the generator writes components in this order. The hydration markers are not in the output. The attributes `class` and `style` come after the others, and `class:` and `style:` directives are evaluated in document order, one of the orders that [[ref:ssr.single-pass]] allows. Snippets are not passed as props. A promise in an await block never settles, and there are no `await` expressions, so async mode differs from sync mode only in `hydratable`. A template is rendered at most 20 times (`Cfg.fuel`); reaching the bound is an outcome of its own. `topList`, the condition for parsing the head, admits the elements of `safeNames`, `title`, `meta` and `link`; the content of a `title` is tokenized as data, which gives the same characters for escaped text. The text of the script of `hydratable` is not compared by the tests.

**Command.** `ssr-run` runs a sequence of renders of components given as JSON in one world, and gives what each returns or throws, what user code logged, the entries of the `Map` and the variables of the module. `tools/lean-packages/18-ssr-hydration-02.js` generates `tests/suite/90-formal-pkg-18-ssr-hydration-02`. The tests do not combine `onDestroy` with `bind:` or with boundaries that fail, where the reference loses or repeats callbacks ([[ref:sec-annex-f-ondestroy-server-rerender]], [[ref:sec-annex-f-ondestroy-server-boundary]]).

## Server output of bindings {#sec-annex-d-ssr-pkg-11-04}

`Pkg11Bindings04.lean` and `Pkg11Bindings04{Start,Tree,Elements,Reach,Options,Command,Examples,Axioms}.lean`; command `ssr-bindings`; generator `tools/lean-packages/11-bindings-04.js`.

**Definitions.** The templates of the server model with binding directives and spread attributes in start tags: `BItem` is an attribute, a spread attribute or `bind:name={place}` or `bind:name={getter, setter}`; `BNode` has text, `{@html}`, elements, `svelte:element`, every block, snippets, components and boundaries. `bindingTable` is [[ref:sec-bind-targets-table]] with its column "Server". A computation `M` keeps the calls of getters, also when it throws. `startTag` evaluates the items in order (`itemStep`, `bindStep`) into entries; `setEntry` keeps the entry of a binding when a spread attribute gives the same name. `dataOf` and `contentOf` are the attributes and the content that result, `optionOn` is the comparison of an option with its select, `bRender` renders a template and `bssr` serializes it with the markers of [[ref:sec-annex-d-ssr-markers]]. `ServerValue` is the server value of [[ref:sec-bind-server-rendering]].

**Theorems.** All are for every program, host, scope and number of calls before.

- `server_omitted`, `serverNo_iff`: [[ref:bind.server.omitted]]. `server_file_value`: [[ref:bind.server.file-value]]. `server_group_no_value`: the last sentence of [[ref:bind.server.group]]. `server_setters`: the setters of [[ref:bind.server.function]]. Each says that a change of every start tag of a component changes neither the output, nor the exception, nor the calls (`bssr_map`).
- `server_value`, `value_as_attribute`: [[ref:bind.server.value]]. `server_default_value`: [[ref:bind.server.default-value]]. `server_group`, `includes_array`: [[ref:bind.server.group]]. `server_textarea`, with `areaDefault_text` for `defaultValue` and `dropLF_guard` for the line feed that is added: [[ref:bind.server.textarea]]. `server_content`, `server_content_dynamic`: [[ref:bind.server.content]]. `page_input` and `page_text`: the HTML parser reads the values back.
- `Reached` holds for the nodes of the source that are rendered, with their scope and the `select` that their options read. `bList_elements`, `bssr_elements`: every element of the output is what `bNode` gives for such a node. `element_alone`: it is rendered as in a component that consists of it, which carries the theorems on single elements to all elements that are not in a `select` or have no children.
- `server_select`, `option_rendered`, `option_rendered_dynamic`, `option_value_attr`, `matches_iff`: [[ref:bind.server.select]]. Every option in the output of the select, at any depth, comes from an option of the source that is rendered there, and is selected exactly when that one matches or has the attribute itself.
- `bound_stays`, `server_flag`: [[ref:bind.server.spread]], the latter for `checked` and `open`; the theorems above allow any spread attributes around the directive.
- `serverValue_fn`, `startTag_calls`, `server_calls`: the getters of [[ref:bind.server.function]].

`Pkg11Bindings04Examples.lean` has start tags that satisfy the hypotheses and render.

**Simplifications.** Of the bindings on components only `bind:this` is modelled. Left out are the keys of `{#each}` and `{#key}` blocks and rejections of awaited values, as in [[ref:sec-annex-d-ssr-render]]. The options in a `select` that a `svelte:element` renders are not compared with its value. The value of an option without a `value` attribute whose content is neither text nor one expression tag, for which [[ref:html.select.server-compare]] gives no value, matches nothing. The parser of [[ref:sec-annex-d-ssr-parse]] does not admit `textarea`, so `server_textarea` states that its tokenizer reads the content back and, apart from it, that dropping a first line feed gives the value.

## Calls of hydratable: fn, the current render, concurrent renders, warnings {#sec-annex-d-ssr-pkg-18-03}

`Pkg18SsrHydration03.lean`, `Pkg18SsrHydration03Inv.lean`, `Pkg18SsrHydration03Replay.lean`, `Pkg18SsrHydration03Proofs.lean`, `Pkg18SsrHydration03Values.lean`, `Pkg18SsrHydration03Moments.lean`, `Pkg18SsrHydration03Client.lean`, `Pkg18SsrHydration03Examples.lean`, `Pkg18SsrHydration03Command.lean`.

**Definitions.** A server program (`Stm`) calls `hydratable`, awaits, starts asynchronous and synchronous renders, renders child components, defines and calls functions, and starts work that nothing awaits. `step` runs one statement of the running task or resumes a waiting one; `Reach` allows every order of the tasks that are ready. The machine finds the current render as the reference does, with a module variable and an execution context of each task (`getRenderContext`); separately, every piece of code records its reasons to run (`Origin`), from which `owner` gives the current render of sec-hydratable-server. `hydratable` extends `Hydratable.hydratableSrv` with the development mode comparison, `finishHydr` and `complete` give the result with `Hydratable.serializeHydratables` and `Api.renderComponent`. Promises (`TProm`) have a settlement time and an outcome; `TV` are values with nested promises. `Client.cstep` is a client machine with the variable `hydrating`, `hydrate`, recovery, `mount` and functions called later. The command `hydratable` runs both machines.

**Theorems.**

- `first_call`, `throwing_call`, `call_logged`, and with the table itself `entry_iff`, `first_call_table`, `throwing_call_keeps`: [[ref:api.hydratable.server.value]].
- `context_required`, `context_throws`, `owner_none`: [[ref:api.hydratable.server.context]].
- `await_suspends`, `task_waits`, `task_call`, `awaited_unfinished`, `async_context`: [[ref:api.hydratable.server.async-context]].
- `isolation`, `isolation_values`, `isolation_two`: [[ref:api.hydratable.server.isolation]].
- `content_produced`, `content_moment`, `content_fixed`, `content_table`, `content_kept`, `unresolved_warnings`, `unresolved_iff`, `unresolved_waits`, `unresolved_out`: [[ref:api.hydratable.server.unresolved]].
- `content_error`: the result of a render has no exception exactly when no step of the run let an uncaught exception end a piece of work that its content awaits (`Clean`). This is the hypothesis `y.err = none` of the theorems on results.
- `clobbering`, `clobbering_code`, `clobbering_fails`, `tser_differ_iff`: [[ref:api.hydratable.server.clobbering]].
- `Client.not_hydrating`, `Client.mount_calls`, `Client.flag_agrees`: [[ref:api.hydratable.client.not-hydrating]].

**Simplifications.** The function given to `hydratable` reads and changes a shared state and the clock but does not itself call `hydratable`. Values are trees: a promise that occurs twice is two promises. A render that fails settles at the latest at the time that the model gives. When several things fail, the model reports an uncaught exception of the content first, then the failures of the comparisons in the order of the calls, then those of the entries, which is the order of [[ref:sec-serializehydratables]]. The other components of a render continue after one of them throws, which is implementation-defined for an asynchronous render. A call after the end of the content, made by work that nothing awaits, is implementation-defined; in the model it extends the result while the render still waits for promises, and does not change it afterwards. Client scripts have no `await`.

## Failed mounts, failed hydration and recovery {#sec-annex-d-ssr-pkg-18-04}

`Pkg18SsrHydration04{,Step,Mount,Claim,Hydrate,Tear,Server,Command,Examples,Axioms}.lean` (namespace `SvelteSSR.Pkg18SsrHydration04`). The command `hydrate-fail` runs the definitions; `tools/lean-packages/18-ssr-hydration-04.js` generates the tests.

**Definitions.** A state `St` has the nodes of the document (`kind`, `kids`), the containers of effects and what was made in each of them (nodes, text effects, listeners of the window, the document and the body, callbacks and intros that wait for the flush, content that waits for async work), the warnings and a log. A template `Tm` has texts, `{@html}`, elements with intros, global listeners, `$effect`, blocks, components, boundaries, waiting content, and exceptions at any step. `inst` instantiates a template step by step, creating nodes or claiming those at a cursor. `St.destroy` is [[ref:sec-destroyeffect]] on the containers under a root; nothing else undoes a failed attempt. `mount`, `hydrateRoot`, `recover` and `hydrate` are [[ref:sec-mount]], [[ref:sec-hydrateroot]] and [[ref:sec-hydrate]]; the component that `hydrate` hydrates and the one that it mounts after a failure are two arguments. `settle` instantiates content whose async work has settled. `evL`, `trL`, `lisL`, `qL`, `cellsL` and `waitsL` give the meaning of a template without a state: its log and exception, the shown tree, the listeners, what the flush runs, the variables read, the waiting content. `srvL` are the trees that a server output of a template can have, `takesL` those that the template claims exactly when given nodes follow them, and `Failed` the three failures after which `hydrate` recovers.

**Theorems.**

- `inst_step`, `destroy_step`: every instantiation, also one that fails, records what it makes in its container or below it, and destroying the container gives back the state before it. `inst_out`, `inst_made`: a creation has the meaning of the template.
- `mount_throw`: [[ref:api.mount.throw]]. `mount_throw_cleanup`: [[ref:api.mount.throw-cleanup]].
- `recovers`, `recovered`, `recovered_throws`, with `Failed.no_marker`, `Failed.srv_trailing`, `wrong_node` and `Failed.srv_user` for the causes: [[ref:api.hydrate.no-output]], [[ref:api.hydrate.mismatch-recover]], [[ref:api.hydrate.user-exception]], [[ref:api.hydrate.recover-cleanup]], [[ref:api.hydrate.recover-intro]]. `recovered_unmount`: the returned object is that of the mounted instance.
- `attempt_destroyed`, `gone_step` ([[ref:api.hydrate.recover-cleanup]]): after a mismatch or a user exception, and before `hydrate` mounts or throws, the destruction of the attempt calls the teardown functions of all effects with one that the attempt has added, and of no other effect; the callbacks of the attempt that wait for the flush never run. An effect that has run and has a teardown function, such as an `$effect.pre`, is an entry of the same list as the listeners.
- `not_recovered`: [[ref:api.hydrate.no-output-no-recover]], [[ref:api.hydrate.mismatch-no-recover]], [[ref:api.hydrate.user-exception-no-recover]].
- `svelte_error`, `svelte_error_srv`: [[ref:api.hydrate.svelte-error]].
- `inst_warn`, `mismatch_warning`, `no_mismatch_warning`: [[ref:hydrate.mismatch.warning]].
- `inst_takes`, `trailing`, `trailing_total`, `not_trailing`, and `ssr_trailing` for `SvelteSSR.hydrate`: [[ref:hydrate.mismatch.trailing]]. `takesL_or` is the case of a text after the content: a text run that was empty on the server claims it ([[ref:hydrate.text.repair]]), and it is a node of the content then; otherwise it is a mismatch.
- `settle_mismatch`, `claimTask_trailing`, `claimTask_wrong`: [[ref:api.hydrate.mismatch-async]].

**Simplifications.**

- A template is a component for given values of its expressions; blocks do not change their branch after the instantiation, and an assignment only runs text effects.
- An element claims any element: tag names and attributes are not compared. A block whose server branch is another one is repaired by removing the nodes of that branch.
- The content of a `failed` snippet is created at once, not in a boundary task. A mismatch is not handled by a boundary.
- An exception of content that settles later is only logged; the boundaries around such content are not modelled.
- `trailing_total` assumes that no two text runs of the component are adjacent (`sepL`), as the compiler makes one run of adjacent texts and expression tags; the comment that the server writes before a child component that starts with a text is not modelled. The merge of a text of 65536 code units or more with the texts after it ([[ref:hydrate.text.split]]) is not modelled either.
- A boundary has a `failed` snippet that shows a text and does not throw. A boundary that does not handle an exception is written as its content.
- Intros have no duration: the model says which ones are played by the next flush, with the scheduling decision of `SvelteRender.Motion`.

## What a successful hydration repairs, runs and identifies {#sec-annex-d-ssr-pkg-18-05}

`Pkg18SsrHydration05.lean`, `Pkg18SsrHydration05Proofs.lean`, `Pkg18SsrHydration05Attrs.lean`, `Pkg18SsrHydration05Reqs.lean`, `Pkg18SsrHydration05Examples.lean`, `Pkg18SsrHydration05Command.lean`.

**Definitions.** A template (`Tm`) has text sequences, elements with static, dynamic and spread attributes, actions and attachments, `{@html}` tags, `{#if}` blocks and component instances with `$props.id()`, `$effect` and `onMount`. `srv` renders it on the server and `ser` gives the nodes that parsing the output yields. `inst` instantiates it on the client: with no cursor it creates nodes (`mount`), with a cursor it claims those of the target (`hydrate`). The two sides read two environments that nothing relates. `entries` is the merged list of the attributes, `applyAll` applies it to the state of an element (`ElSt`: content attributes, and the `value` and `checked` properties), with `setAttrIn` and `keepsServerValue` of `Hydrate.lean`. `inst` queues callbacks, and `flush` runs them. The nodes of the instance are the DOM of the model, so a Text node that the claim skips is not in it. `Split` relates the parsed output to the same nodes with texts in several Text nodes, of which the first has at least 65536 UTF-16 code units. `Holds` says that a target contains a server output, possibly split, with other nodes around it. `IT.at_` gives the instance at a path.

**Theorems.**

- `hydrate_succeeds`: no difference of values makes the hydration of a server output fail.
- `attribute_repair`, `repair`, `entries_mem`, `attribute_warning`, `no_warning`: [[ref:hydrate.attribute.repair]], [[ref:attr.runtime.hydration-src]].
- `text_split`, `hydrate_split`, `srv_text`: [[ref:hydrate.text.split]].
- `html_warning`, `html_no_warning`: [[ref:hydrate.html.no-warning]], [[ref:html-tag.hydrate.warning]].
- `effects`, `inst_cbs`: [[ref:hydrate.effects]].
- `props_id`: [[ref:hydrate.props-id]].

The proofs rest on `inst_srv` (the client claims all nodes of the server output, and its instance corresponds to the server's, `HydL`), `inst_split` (split texts do not change an instantiation) and `HydL.at_` (what is at one path corresponds).

**Simplifications.** The model starts from the parsed server output; that parsing gives these nodes is proved for the core language (`RoundTrip.lean`). There are no `{#each}`, `{#key}` and `{#await}` blocks, no snippets and no `svelte:` elements; the condition of a block is a variable. The content of an `{@html}` value is one opaque node. `class` with an array or an object, `class:` and `style:` directives, the `value` of `select`, `option` and `progress`, event handlers, `defaultValue`, `muted`, `autofocus`, the attributes that are set through another property (such as `translate`) and the value sanitization of an `input` are left out; a boolean attribute is taken to reflect its property. A `style` value is taken as a String that the browser does not change. The text that the server renders in a `textarea` is its `value` property and not a child; the client removes it. A `value` or `checked` property that is `undefined` or `null` is the empty String or `false`, also with a spread attribute, as [[ref:hydrate.attribute.repair]] says; the reference keeps the server's value ([[ref:sec-annex-f-hydrate-nullish-property]]). `src` values are compared as Strings, not as URLs, and there are no `svelte-ignore` comments. Expressions are literals, variables and the constant of `$props.id()`; callbacks read and write no state, and there is no `$effect.pre`. A change after hydration (`App.update`) is modelled for texts only (the others are in `FullUpdate.lean`). A text is split between code points. An `{@html}` value that is empty on the client only keeps the server content, which is implementation-defined; a hydration mismatch gives `none`, and the recovery is in [[ref:sec-annex-d-ssr]] (package 18-ssr-hydration-04).

**Command.** `hydrate-repair` hydrates or mounts a component given as JSON over its server output, with other values on the client. `tools/lean-packages/18-ssr-hydration-05.js` generates `tests/suite/90-formal-pkg-18-ssr-hydration-05`.

## Server rendering of blocks and hydration of other lists {#sec-annex-d-ssr-pkg-09-control-flow-08}

`SvelteSSR/Pkg09ControlFlow08.lean` adds to the server renderer a log of what it does. `Pkg09ControlFlow08Blocks.lean` has the theorems about if, each, key and await blocks on the server. `Pkg09ControlFlow08Lower.lean` states them for the blocks of the source, through lowering. `Pkg09ControlFlow08Hydrate.lean` and `Pkg09ControlFlow08Shape.lean` prove that a template hydrates over the server output of other values. `Pkg09ControlFlow08Axioms.lean` audits every theorem; `Pkg09ControlFlow08Examples.lean` has build-time checks and examples that satisfy the hypotheses.

### Definitions {#sec-annex-d-ssr-pkg-09-control-flow-08-defs}

- `Ev`: an event of server rendering: the evaluation of an expression, of the attributes of an element, a value that an await block renders, and a call of `then` with its two arguments (`Arg`: null or the function that does nothing).
- `ThenStep`, `TCtx.thenBody`: what the method `then` of a thenable does while it is called: calls of its first and second argument, and an exception.
- `lRender`, `lSsr`: `sRender` and `ssr` with the log. The calls of `then` can throw.
- `noKeys`: a template without the keys of its each and key blocks.
- `Settle`, `derived`, `Unhandled`: what becomes of a promise, of the promise that `then` returns, and an unhandled rejection, as in ECMA-262.
- `Of`: an instance of a template: its constructs, with any branches, items and values. `Agrees`: two instances show the same snippets and `svelte:element` tags at the places that both have. `Still`: a program without render tags and `svelte:element`.
- `Like`: the hydrated nodes are the client's, except the attributes and the nodes of HTML tags whose server value hydration keeps.

### Theorems {#sec-annex-d-ssr-pkg-09-control-flow-08-theorems}

- `lRender_snd`, `lSsr_snd`: without the log, the renderer is `sRender` and `ssr`, when every call of `then` returns.
- `if_server_selected`, `if_server_else`, `if_server_throws` ([[ref:if.server]]): the tests are evaluated in order up to the first truthy one, and its fragment, or the else fragment, is the output.
- `lower_if`, `if_block_server` ([[ref:if.server]]): lowering keeps the branches in source order and gives no nodes for a missing else fragment, and the same statement for a block of the source.
- `lower_await`, `await_block_pending_none` ([[ref:await.server.pending]]), `await_block_value_none` ([[ref:await.server.value]]): a source block without the selected clause has no output.
- `await_server_expr_throws`, `await_server_pattern_throws`: an exception of the expression, or of the pattern of the then clause, is that of the block.
- `server_ignores_keys`, `ssr_ignores_keys` ([[ref:each.server.key]], [[ref:key.server.no-evaluation]]): the keys can be replaced by any others without a change of the log and of the result.
- `await_server_pending`, `await_server_unsettled` ([[ref:await.server.pending]]) and `await_server_value` ([[ref:await.server.value]]): a thenable gives the pending fragment, whether it is settled or not, and another value the then clause.
- `then_called_once`, `await_server_then_throws`, `await_server_calls_first`, `no_unhandled_rejection` ([[ref:await.server.rejection]]).
- `each_hydrate_count`, `each_hydrate_count_agrees`, `hydrate_other_values` ([[ref:each.hydrate.count]]): the client's values and the server's are arbitrary. The hypotheses are on the template (`neat`: no two text runs next to each other in a fragment, and attributes with a name; lowering joins consecutive texts, also around const tags, but it is not proved that every lowered template is `neat`, and one with an optional render tag between two texts is not) and on the render tags and `svelte:element`s (`Still`, or `Agrees`).

### The command `ssr-blocks` and generated tests {#sec-annex-d-ssr-pkg-09-control-flow-08-tests}

`svelte-model ssr-blocks` renders a program for each set of values and gives the HTML or the exception with the log, and hydrates the output of one set of values with another. `tools/lean-packages/09-control-flow-08.js` writes `tests/suite/90-formal-pkg-09-control-flow-08` (8 tests, 2 of them pseudorandom). In the server tests every expression of the template records its evaluation and the thenables record the receiver and the arguments of `then`. All pass against the reference implementation.

### Simplifications {#sec-annex-d-ssr-pkg-09-control-flow-08-simplifications}

- Initializers of const tags, default values in patterns, and props are evaluated but not logged.
- A thenable calls its arguments only while `then` is called; a later call is that of a native promise (`derived`).
- Hydration over a render tag that shows another snippet, or a `svelte:element` with another tag, is not covered. The reference does not compare the nodes there.

## Events on the server and their replay {#sec-annex-d-ssr-pkg-12-events-07}

`Pkg12Events07.lean` and `Pkg12Events07{Server,Output,Hydrate,Replay,Command,Examples,Axioms}.lean`; command `events-server`; generator `tools/lean-packages/12-events-07.js`.

**Definitions.** `ENode` is the template of [[ref:sec-annex-d-ssr-pkg-11-04]] with the items of a start tag that matter here (`EItem`): attributes, event attributes among them (`isEventAttr`), spread attributes, bindings, `use:` directives and attach tags. `MayReceive` is "may receive load events" of [[ref:sec-event-replay]] and `replayed` the replayed types. A `Recorder` is an implementation's choice of the text of a recording attribute; it may give none (`noRec`). `esrv` renders a program on the server: `lowerP` drops the event attributes, adds the recording attributes, and `bssr` renders the result. `serverEl`, `hydEl` and `clientEl` are the attributes of one element after server rendering, hydration and client rendering, on the attribute model of `Pkg18SsrHydration05`. The replay runs on `rRun` of `SvelteRender/BindEventsIntReplay.lean`, with steps that connect and disconnect the element.

**Theorems.** Those on `esrv` are for every program, host, scope and recorder.

- `server_omitted`, `server_removed`: [[ref:event.server.omitted]]. Other handler expressions change neither the output, nor the exception, nor the calls; without recording, the output is that of the program without event attributes.
- `spread_server`, `spread_server_removed`: [[ref:event.spread.server]]. Properties with event handler names have no influence, whatever their values.
- `replay_server_others`, `server_element`: [[ref:event.replay.server]]. Every element of the output comes from a start tag of the program (`FromTag`); it has recording attributes only if it is a load/error element that may receive load events, and then for its replayed types.
- `server_names`: an attribute of the output whose name is an event handler name is an ordinary attribute of the source with that name (such as `ONCLICK="x"`) or a recording attribute.
- `hydrated_as_unrecorded`, `no_recording_attribute`, `attributes_removed`, `attributes_differ`: [[ref:event.replay.attributes-removed]]. The last is for values that differ between the server and the client; it excepts the attributes of [[ref:attr.runtime.hydration-src]]. An example shows that the restriction to elements that are not conflicting is needed.
- `disconnected_run`, `replay_iff`: [[ref:event.replay.disconnected]].

`Pkg12Events07Examples.lean` shows that the hypotheses are satisfiable, with the host of the command.

**Simplifications.** The names of the recording attributes are `onload` and `onerror`; their text is arbitrary. An implementation that records with other names is outside the model, but not outside the generated tests. Hydration of attributes is stated for one element; its spread objects have no function values, and an attribute `class` or `style` with directives is one attribute with the merged value. For `src={x} SRC={y}` the model gives the last value on both sides; the reference keeps the first at hydration, because of [[ref:attr.runtime.hydration-src]]. The replay is that of one element. An attribute `ONCLICK="x"` next to a spread attribute is serialized by the model, but not by the reference, which follows [[ref:attr.server.spread]]. A successful render is assumed for `server_element` and `server_names`.

**Generated tests.** `tests/suite/90-formal-pkg-12-events-07` has 13 tests. Two are expected failures ([[ref:sec-annex-f-event-select-server]]).

## Head content and elements without output: server and hydration {#sec-annex-d-ssr-pkg-16-07}

The modules `SvelteSSR/Pkg16SpecialElements07*.lean` (package 16-special-elements-07) model the server output and the hydration of `svelte:head` ([[ref:sec-svelte-head-server]], [[ref:sec-svelte-head-hydration]]), title elements ([[ref:sec-svelte-head-title-server]]), and `svelte:window`, `svelte:document` and `svelte:body`. `svelte-model head-hydrate` runs the definitions below; `tools/lean-packages/16-special-elements-07.js` generates `90-formal-pkg-16-special-elements-07` from it (20 tests).

**Definitions.**

- `Node` is a template: text runs, elements, `{@html}` tags, title elements, blocks that have a branch for each key that an expression gives (if, each, key, render tag), components with their identity, `svelte:head`, and `glob` for the three elements without output.
- `srvN`, `srvL`, `srvH` and `render` are the server. An oracle (`Orc`) answers the expressions; an evaluation may change the state of the user code and throw. A title element assigns the title of the render, which is output after the head content.
- `DN` is a node of the document with an identity, and `Op` an operation on nodes that it names by identity: set a text or attributes, remove, insert before or after a node, append to `document.head`. The client changes the document only by operations.
- `mkN` creates an instance, `claimN` hydrates it over the server-rendered nodes, and `updI` runs its effects for new values. For a `svelte:head`, `claimH` looks in `document.head` for the first marker of its component, removes it and claims the nodes after it; without one, `newL` creates the content, which is appended.
- `mount`, `hydrate`, `World.update` and `World.unmount` are the functions of a page (`World`).
- `Page full` is the hypothesis on the document before hydration: it has the nodes of the server output among other nodes, with all head blocks (`full`), or with those of the first instances of each component. `Live` says that a document shows an instance: its nodes are in the target between other nodes, and each content of a `svelte:head` element is in one of the slots of `document.head`.

**Theorems.** They hold for every template and all values.

- `title_server`, `title_server_values`, `title_text`, `title_escaped` ([[ref:svelte-head.title.server]]): the head is the head content without title elements, followed by the title element rendered last; its escaped text is read as the characters of the title text.
- `glob_server` ([[ref:svelte-window.server]], [[ref:svelte-document.server]], [[ref:svelte-body.server]]): a template and the template without these elements have the same render for every oracle, with the same state afterwards; so none of their expressions is evaluated.
- `no_output` ([[ref:svelte-window.no-output]]): templates that differ only in these elements give the same document, with the same identities, when mounted or hydrated and after any flushes.
- `svelte_head_hydrate` ([[ref:svelte-head.hydrate]]): hydration emits no warning, keeps every node except the opening markers of the head blocks, adds no content to `document.head`, and keeps the `title` element. After any flushes the document shows what the template renders for the last values in the same slots. `Live.once`: `document.head` has each content exactly once. `Live.keeps`: a flush removes only nodes of an `{@html}` tag whose value changes and of a branch whose key its block no longer gives.
- `svelte_head_hydrate_missing` ([[ref:svelte-head.hydrate.missing]]): when head content is missing, for all instances or some, hydration emits no warning and keeps the body; the missing content is created once, after all nodes of `document.head`, is updated in place, and is removed by `unmount` (`Live.unmount`), which leaves the other nodes.
- `svelte_head_hydrate_missing_any`: the same for any choice of the missing contents, when the markers identify the instance. `label` gives each component element the identity of its place, with the keys of the blocks around it; it changes nothing else of the output (`label_out`), and the identities of a render are different (`label_nodup`).

`Pkg16SpecialElements07Examples.lean` has pages that satisfy `Page` with all, some and none of the head blocks, among other nodes, and one that satisfies `PageAny`, where only the head content of the second of two instances is there.

**Simplifications.**

- The hydration markers are those of the model ([[ref:sec-svelte-head-hydration]] leaves them to the implementation): one before each text run and around each block, component, `{@html}` value and head content. The marker of head content is given by the identity in the template. The command uses the name of the component, as the reference uses a hash; then an instance claims the first block of its component, and `svelte_head_hydrate_missing` takes the blocks that are there to be those of the first instances. With the identities of `label` there is no such restriction. The requirement leaves out a document with the head content of a later instance of a component and without that of an earlier one (Annex E), so `svelte_head_hydrate_missing` covers what is required, and `svelte_head_hydrate_missing_any` is stronger.
- Components in head content that is missing still look for their own head content in `document.head`; the reference then creates it.
- A title element occurs directly in `svelte:head` content or in a block; the content of a `svelte:element` with a title element is taken as a block with one key.
- The nodes that the HTML parser makes of the server output are a hypothesis of `Page`. The `title` element is kept apart from the other children of `document.head`.
- The head content of a component inside `svelte:head` content comes after that of the outer element in the output; the reference writes it inside, which is the defect [[ref:sec-annex-f-head-nested-server-order]].
- The client hydrates with the values of the server; repairs are the subject of [[ref:sec-hydration-repairs]]. A mismatch is any node other than the expected one, and the page is then mounted again.
- Attributes are written as a whole, `{@html}` values are given as nodes without comments, and raw text elements, namespaces and bindings are left out. A block updates its branches before it creates and removes some, and branches that stay are taken out and put back.

## Ordinary instances of custom element components, and custom elements in server output {#sec-annex-d-ssr-pkg-19-08}

The files `SvelteSSR/Pkg19CustomElements08*.lean` render, mount and hydrate programs of components with `slot` elements that are compiled with or without the custom element option, and with spread attributes. The option changes the module (`compile`): the names that a rest element of `$props()` leaves out, and the style sheets. The code of a slot element is the same; it creates a native `slot` element when its instance has a host with a shadow root ([[ref:sec-instantiatehostedslot]]).

| File | Contents |
| --- | --- |
| `Pkg19CustomElements08.lean` | the language (`Node`), compilation, start tags on both sides (`srvTag`, `cliTag`), slot maps, instances (`run`, `start`), `renderApp`, `mountApp`, `hydrateApp`, the calls on custom elements (`perform`, `claim`) |
| `Pkg19CustomElements08Slots.lean` | ordinary instances and slots |
| `Pkg19CustomElements08Names.lean` | the names of spread attributes on the server |
| `Pkg19CustomElements08Data.lean` | custom elements during hydration |
| `Pkg19CustomElements08Command.lean`, `Pkg19CustomElements08Examples.lean`, `Pkg19CustomElements08Axioms.lean` | the subcommand `ssr-pkg-19-custom-elements-08`, satisfiability of the hypotheses and examples, axiom audit |
| `tools/lean-packages/19-custom-elements-08.js` | generates the 36 tests of `tests/suite/90-formal-pkg-19-custom-elements-08` |

- `run_modules`, `mount_ordinary`, `hydrate_ordinary` ([[ref:ce.slot.regular-instance]]): what a program renders does not depend on which of its components are custom element components. `no_native_slot`: such instances have no native `slot` element of the runtime at any depth. `slot_content`, `slot_snippet`, `slot_fallback` with `comp_instance`: the slot element of a child component renders the passed content, the snippet block, or its fallback, in place. `hosted_slot`: with a host, the same code creates the native element.
- `render_ordinary`, `render_same` ([[ref:ce.server.ordinary]]): `render` gives the same HTML, or throws the same exception, with and without the option; the head lacks only the style sheets of the custom element components.
- `spread_attrs` ([[ref:ce.data.server-spread-case]]): the attributes of a start tag with a spread attribute are the entries of the merged object that are kept, each under the name `spreadName`. `spread_custom_element`, `spread_html`, `spread_foreign`: that name is the key on a custom element and in SVG and MathML, and the key in lower case on other HTML elements. `custom_element_names`, `html_names`: every attribute name of the output is one of these. `html_attr`: the attribute is in the text of the start tag under that name.
- `hydrate_data` ([[ref:ce.data.hydration]]): hydration of any children of the target performs the calls of a mount: for each custom element, in document order, one call for each attribute, in source order, with the value of the client. Each call assigns the property, removes the attribute or sets it (`firstAct`); it never does nothing because of what the server rendered. `el_data`, `ce_calls`: every custom element of a template has these calls, and for which attributes. `hydrated_attrs`, `hydrated_attr_value`: an attribute for which no property is assigned ends in the state of the client, whatever the server rendered; it is removed when the client value is undefined or null.

The `data-*` tests hydrate the output of the server itself, for values other than those of the client. The defined elements record the attributes that the parser sets and then the calls of the client, so the tests check both sides of the model and that the elements are kept. The `slots-*` tests also compare the DOM after an update of the props with the model for the new props.

Simplifications:

- **Constructs.** There are no `await` and key blocks, `svelte:element`, `svelte:head`, bindings, transitions or component exports. Special rules for `input`, `textarea`, `select` and `option` are not modelled; the tests do not use these elements. The model renders for given props, and has no updates of its own (that the DOM after an update is the one for the new props is only tested): slot props are values, not signals, and they are evaluated only when the slot is filled.
- **Names.** Only ASCII letters of the name of a spread attribute are converted to lower case; whether other letters are is implementation-defined ([[ref:attr.server.serialize]]). Prop names that start with `$$` are reserved: `$$host` is a key of its own (`Key`). A `children` attribute, and a `children` snippet next to implicit content (a compile error), are not excluded. Of two groups of content for one slot the first is used.
- **Hosts.** A host is only the information whether it has a shadow root. For a host without one, the slot map is empty; the slots object of [[ref:sec-custom-element-lifecycle]] is that of the packages on hosts.
- **Order.** The merged object keeps an entry at the position of its last write, so the order of attributes in the output is not that of ECMAScript objects; the tests compare sorted attributes.
- **Client attributes.** On an element that is not a custom element, a value that is not a String, on a name other than `data-*` and `aria-*`, is outside the model (`{ "model": ... }` in the output of the subcommand), as in `SvelteRender`. Listeners in spread objects are not attached.
- **The key.** The `is` attribute gives the key only when it is static text ([[ref:sec-annex-d-elements-pkg-19-07]] has the others).
- **Hydration.** A different number of items of an each block is a mismatch, where hydration would repair it. After a mismatch the trace has the calls on the new elements only, not those made before the mismatch on elements that are then removed.
- **Earlier model.** `Pkg11Bindings04` lowercases spread names on every HTML element, custom elements included; its theorems on spread attributes are about names in lower case there, and this package has the rule for custom elements.

## Deriveds and effects during server rendering {#sec-annex-d-ssr-pkg-05-09}

`Pkg05DerivedEffects09.lean`, `Pkg05DerivedEffects09Effects.lean`, `Pkg05DerivedEffects09Value.lean`, `Pkg05DerivedEffects09Trace.lean`, `Pkg05DerivedEffects09Later.lean`, `Pkg05DerivedEffects09Reqs.lean`, `Pkg05DerivedEffects09Replay.lean`, `Pkg05DerivedEffects09Calls.lean`, `Pkg05DerivedEffects09Examples.lean`, `Pkg05DerivedEffects09Command.lean`.

**Definitions.** A program (`Exp`, `Prog`) is an expression with a table of the code of its functions: state variables, deriveds declared at any place (module, component, function, class, other derived), functions and objects as values, assignments, exceptions, components, texts of templates, and the rune calls `$effect`, `$effect.pre`, `$effect.root` and `$effect.tracking` as expressions at any position. `eval` runs it on a store of cells, with a bound on the depth, and writes a trace (`Ev`): creations, writes, reads, assignments, and calls of the functions of deriveds. A derived (`Cell.der`) has its function, whether it was created during a render, an assigned value and a kept result; `readC` is a read ([[ref:sec-derived-runtime-server]]). Whether an exception is kept is a parameter ([[ref:sec-annex-e-05-derived-effects]]). `value` and `den` give the value of a derived and of an expression in a store without a runtime. `createdIn`, `assignedIn`, `keptIn`, `openIn` and `currentIn` read a trace, and `Ok` says which event may follow a trace. `strip` replaces the rune calls of effects by constants, and `mapArgs` replaces their arguments.

**Theorems.**

- `eval_strip`, `run_strip`, `run_mapArgs`, `root_noop`, `root_stop`: a program runs exactly as the program without rune calls of effects, and the arguments of these calls have no influence ([[ref:effect.server]], [[ref:effect.server.arguments]], [[ref:effect.root.server]]).
- `eval_inv`: the trace of every run consists of allowed events. From it follow, for every program: `first_read_calls`, `read_result`, `called_by_read`, `never_read`, `state_current` ([[ref:derived.server]]); `memo_read`, `memo_once` ([[ref:derived.server.memo]]); `override_read` ([[ref:derived.server.override]]); `outside_read_calls` ([[ref:derived.server.outside-render]]).
- `declaration`, `due_read_runs`, `first_read_runs`, `outside_read_runs`: a call in the trace is a run of the function that the declaration of the derived gave, in the store of the time of the read, and its completion is the result of the read, for every function ([[ref:derived.server]], [[ref:derived.server.outside-render]]).
- `eval_agrees`, `read_value`, `outside_read_value`: an expression that only reads completes with its value in the current store, although the runtime keeps results.
- `eval_kept`, `error_later`: while nothing that a derived reads is changed, every read gives the same result, over any code. `eval_alike`, `error_again`: the completion of any code depends only on the results of its reads, so an exception comes again when the function reads the same values ([[ref:derived.server.error]]).

**Simplifications.**

- A function has one parameter, `p`, and a scope has the names declared before it, so a function cannot name a variable declared after it. Fields are declared by the constructor in order, and `this` is available in initializers as the fields before.
- `value` and `den` exist only for code that writes and declares nothing; the theorems over traces and `eval_alike` have no such condition. `eval_alike` takes an oracle whose operators do not depend on the names of cells.
- A derived that reads itself throws an exception of the host ([[ref:derived.self-reference]]). An assigned value of a derived created outside a render is kept after writes, which is implementation-defined.
- Update expressions on deriveds are in [[ref:sec-annex-d-lean-pkg-05-derived-effects-02]]. Asynchronous rendering, `onDestroy` and stores are not in this model.

**Generated tests.** `tools/lean-packages/05-derived-effects-09.js` runs `ssr-deriveds` and writes `tests/suite/90-formal-pkg-05-derived-effects-09`. `defect-override-nullish` is an expected failure of the reference ([[ref:sec-annex-f-override-undefined]]).

## Render results with async content {#sec-annex-d-ssr-pkg-08-async-09}

`Pkg08Async09.lean`, `Pkg08Async09Sync.lean`, `Pkg08Async09Ends.lean`, `Pkg08Async09World.lean`, `Pkg08Async09Calls.lean`, `Pkg08Async09Command.lean`, `Pkg08Async09Examples.lean`, `Pkg08Async09Axioms.lean` (namespace `SvelteSSR.Pkg08Async09`).

**Definitions.** A template `T` (text, tags, elements with an attribute, `{#if}`, `{#each}`, `{#await}`, components with a prop and an instance script, boundaries with `failed` and `pending` snippets) has one meaning, `den`: a process `Proc` of concurrent pieces of content that evaluate expressions (`evalE`), run the statements of scripts (`runStmts`), wait for promises, and end with nodes or an exception. A name that a script step sets stands in the template for the computation of its value (`scope`). Reading the result runs this process from top to bottom without waiting (`Proc.sync`, in which `await_invalid` is an exception of the content that would have to wait); awaiting it lets every piece go on as far as the settled promises allow (`Proc.adv`). `step` and `run` are the server: renders side by side that end through `Api.renderComponent`, settlements of promises, and calls of `getAbortSignal()` outside any render, with a log. The relations `Reaches`, `Stops`, `Escapes`, `May` and `At` say on the source what the theorems need: which async content a read reaches, which expressions throw, which exceptions leave a template or can be its reason to fail, and which part is rendered where.

**Theorems.**

- `invalid_iff`, `read_invalid`, `boundary_invalid`: [[ref:async.ssr.sync-invalid]].
- `cut_sync`, `strict_sync`, `cut_sync_reached`, `read_independent`, `read_independent_reached`, `read_independent_ok`: [[ref:async.ssr.sync-independent-step]].
- `quiet_calm`, `read_pending`: [[ref:async.ssr.sync-pending]].
- `den_map`, `effect_pending`: [[ref:async.ssr.effect-pending]].
- `stops_iff`, `boundary_failed`, `boundary_failed_some`, `at_inside`, `await_waits`, `await_failed`, `await_failed_some`: [[ref:async.ssr.error-failed]].
- `ends_error`, `escapes_fails`, `await_rejects`: [[ref:async.ssr.error-rejects]].
- `abort_signal`, `signal_value`: [[ref:async.ssr.abort-signal]]; `abort_signal_outside`: [[ref:async.ssr.abort-signal-outside-render]].
- `calls_throws`, `fork_script`, `fork_template`, `fork_read`, `fork_read_script`, `fork_awaited`: [[ref:async.fork.server]].

**Simplifications.** An element has at most one attribute with an expression, a component one prop; components are not recursive, and there are no snippets other than those of boundaries, no `svelte:head`, `onDestroy` or `hydratable`. The output has no markers. `transformError` returns or throws, and does not return a promise. An awaited render waits for all its content before a boundary is replaced by its `failed` snippet and before the render ends; the signal is aborted at that end, while the reference implementation aborts it as soon as the content has failed, which step 10 of [[ref:sec-rendercomponent]] allows. In the same way, the reference implementation does not wait for the other content of a boundary whose content has failed. Which exception counts when several pieces of content fail is a parameter (`Host.pick`); like the waiting for other content of a failed boundary, it is implementation-defined ([[ref:sec-annex-e-async-list]]). So is whether content depends on a script step because it calls a function that references a binding of the step: the model counts the bindings that the step declares or assigns. When the expression of an `{#await}` block contains an `await` ([[ref:async.expr.await-block]]), what its run does after its first `await` is not in the log. In the same way, nothing is said of the script steps that go on after a read has returned.

**Command.** `pkg-08-async-09` runs `step` on programs and happenings given as JSON, and gives the new entries of the log and the signals after each. `tools/lean-packages/08-async-09.js` generates `tests/suite/90-formal-pkg-08-async-09`.

## Hydration of async content at the level of nodes {#sec-annex-d-ssr-pkg-08-async-10}

`SvelteSSR/Pkg08Async10.lean`, `Pkg08Async10Doc.lean`, `Pkg08Async10Shape.lean`, `Pkg08Async10Thm.lean`, `Pkg08Async10Command.lean`, `Pkg08Async10Examples.lean`, `Pkg08Async10Axioms.lean` (namespace `SvelteSSR.Pkg08Async10`) model [[ref:sec-async-hydration]]. The nodes of the document with their identities (`DN`) and the operations on them (`Op`) are those of [[ref:sec-annex-d-ssr-pkg-16-07]].

**Definitions.**

- `Node` is a template: text runs, elements with attributes, blocks, and boundaries with a `pending` snippet. An expression is known or async (`Ex.wait`). The content of a block is a function of the value of its expression, which covers if, each, key and await blocks, const tags, and the content that depends on a script step.
- `srvL` is the awaited server output, `fullL` what the client shows in the end, and `target` the browser's nodes for the HTML of the output.
- `claimL` hydrates a template at a cursor. A block whose expression is async is skipped up to the marker that closes it (`cut`) and keeps its range (`Inst.held`). A boundary hydrates its snippet and creates its content in a microtask (`Inst.todo`), apart from the document (`mkL`, `Inst.apart`).
- `setL` is a settlement: it sets texts and attributes, hydrates a held range, creates content, and reveals a boundary whose content waits for nothing any more (`reveal`). `micL` is the microtask. `World`, `hydrate`, `World.step` and `World.run` are the page and its events, with a log of the operations.
- `Page` is the hypothesis on the document, `Same` says that the settlements give the values of the server, and `plainL` that a template reaches no boundary with a `pending` snippet.
- `Now` relates the range of the component in the document to the range that the server rendered, along the template: which nodes are the server's, which blocks still wait, and which boundaries show the snippet or the content. `Shows` says the same of the boundaries in content that the client created: the snippet is shown only while an async expression of the content is pending.

**Theorems.** They hold for every template, all values, and every list of events.

- `claimL_upd`, `setL_upd`, `micL_upd`: also for other values, the operations turn the nodes of the instances in the document into those of the instances afterwards, and change nothing else.
- `hydrate_resolved`, `hydrate_now`: [[ref:async.hydrate.resolved]].
- `hydrate_snippet`, `hydrate_pending`: [[ref:async.hydrate.pending]].
- `page_html`: a target with the serialized server output is a `Page` when the output is one that the HTML parser accepts (`wfList`).
- `settles_le`: there are at most as many settlements as async expressions that the template reaches. `can_finish`: from every moment, settlements with the values of the server lead to a page without pending runs.

**Command.** `pkg-08-async-10` hydrates a template over its server output and gives the document, the nodes that are kept and the pending runs after each settlement. `tools/lean-packages/08-async-10.js` generates `tests/suite/90-formal-pkg-08-async-10` from it (19 tests, 6 of them pseudorandom); each test hydrates the output once for each of up to five orders of settlement, and compares the HTML, the identities of the nodes and the set of pending runs after each step. An `{@html}` tag and a `svelte:element` whose expression is async are blocks of the model, whose content is the nodes that they give.

**Simplifications.**

- The hydration markers are those of the model, with one before each text run.
- State does not change during hydration, and expressions do not reject. The values of the expressions that are not async are part of the template. `svelte:head`, listeners, transitions and effects are left out.
- An attribute with several parts is a text; an attribute that is left out because its value is nullish is not modelled.
- Runs of the same name that are pending at the same time settle together. A settlement is complete in one step: the batches of [[ref:sec-async-batches]] are not modelled, because the values that they commit are those that the document has already.
- A mismatch in content that is hydrated later is recorded; the recovery is that of [[ref:sec-annex-d-ssr-pkg-18-04]].

## Whole components (package 00-front-11) {#sec-annex-d-ssr-pkg-front-11}

`SvelteSSR/Pkg00Front11*.lean` run a whole component as one machine: its scripts, template, effects, events and child components, on the client, on the server and in hydration. The theorems are about the definitions that the commands run.

**Definitions.**

- `Tm` and `App` are components: an instance script with `$state`, `$derived`, `$effect`, `$effect.pre`, `onMount`, `onDestroy` and `console.log`, props, which may be bound, and a template of texts, elements with attributes and handlers, `{#if}`, `{#each}` and components.
- `mountApp`, `flushN` and `runClient` are `mount`, `flushSync` and a run with a list of operations (`Op`: a click, a write, a flush, `unmount`). An effect runs again when a source that it read has a new version. The result is a trace: for each operation its side effects and the content of the target.
- An element of the machine has a name with a namespace and handlers of any event type (`Hnd`), and an operation can be any event (`Op.event`); `dispatch` says which handlers it calls. `srv_dom` compares the server output with the DOM of the client for every component (`showL`: with the nodes that the parser makes of the markup of `{@html}`).
- `bodyNodes` and `render` are the server output as nodes and as text. `hydrateApp` and `runHydrate` walk over the nodes of the target, check and adopt them.
- `view` and `effs` are the DOM and the effects of a component for given values of its sources. `Created`, `Flushed` and `Runs` say with them what a run does, without the machine.
- `Core.renderCore` is `render(component, options)` for the core language of SvelteRender, with the synchronous and the awaited result.

**Theorems.**

- `client_mount`, `client_flush`, `client_unmount`, `client_waits` ([[ref:conformance.runtime.client]]): after `mount` and after each flush that ends, the DOM is `view` for the current sources; a write or an event changes it only at the flush; `unmount` empties the target. Effects may write.
- `client_runs`: for every component whose effects do not write and every list of operations, the whole trace is one that `Created` and `Runs` allow. `flush_ev` is the case of one flush, which ends after one batch.
- `client_batch`: for all components, also when effects write, the document is that of the sources `S0` that the last traversal left; a batch first does what `upd` says; then the user effects that run are among `turns` and run in its order, each at most once, and each sees the finished document. The order is the one of [[ref:reactivity.effect.order-update]]: children before parents, and in an `{#each}` the effects of new items before those of the items that stay. If the traversal gives another value to an item variable that an effect reads, the batch traverses the tree again and all effects run in tree order ([[ref:sec-processbatch]] step 5.d; `again`, `redo`).
- `Core.render_profile` ([[ref:conformance.profile.ssr]]): `render` gives an object whose `body` the HTML parser reads as the DOM of the client, and whose `head` as the content of `<svelte:head>`, with the last `<title>` at the end. `Core.render_profile_values` is for any attributes and relates their values. `server_html` is for the components of the machine.
- `hydrate_html`, `hydrate_runs` ([[ref:conformance.profile.hydration]]): `hydrate` on the parsed output of `render` succeeds, and for every list of operations gives the side effects and, but for comments, the DOM of the mounted component.

**Simplifications.** The three requirements are about every component, so these theorems do not close them.

- The machine has no `{#key}`, `{#await}`, snippets, special elements, element bindings, actions, attachments, transitions, stores, proxies, nested effects or async. Its values are `undefined`, Booleans, natural numbers, Strings and arrays of numbers. The generated tests of this package have clicks only. `$effect.pre` does not write.
- `App.ok` says for which components the machine is what the document specifies. The commands refuse the others; for them the theorems are only about the machine. It excludes four cases. A user effect writes a source that a block depends on: the specification runs the block before the next user effect ([[ref:sec-runeagerblocks]]). A derived is read between two writes: the specification compares its versions ([[ref:sec-isdirty]]), the machine its values, so a derived that changes and changes back runs nothing in the machine; therefore no handler reads a derived, and no effect reads one behind which an effect writes. An array is more than a collection of an `{#each}`: the machine compares arrays by their items, not by identity. A block, a `pre` effect or a derived reads the item variable of an `{#each}` without keys, or an effect reads one while an effect writes, or such an `{#each}` contains another one over the same collection: then a second round of the traversal does more than to update texts and attributes, which the machine leaves out. The machine of [[ref:sec-annex-d-ssr-pkg-front-22]] has none of these limits.
- A prop expression is evaluated by each reader. The reference caches it in a derived, which Annex E leaves open. Each item of an `{#each}` with a repeated key is shown once instead of an error.
- A flush has a bound for its number of batches. Traces are compared without comments, and server output also without empty texts.
- `server_html` and `hydrate_html` need `App.good`: element and attribute names that HTML can represent, no adjacent texts, no U+0000. `Core.render_profile` needs an output without a `failed` snippet that is well-formed; the command reports this as `covered`. Server output of bindings, `<select>` and `<textarea>`, styles and hydratables are not in `renderCore`.

**Command.** `whole-component` takes a component and operations and gives the server output and both traces. `render-core` takes a program and gives `body` and `head`.

## Props, `$props.id()`, component bindings and `$inspect` on the server {#sec-annex-d-ssr-pkg-06-props-10}

`Pkg06Props10.lean` (package 06-props-10) models a server render of a tree of components with the parts that [[ref:sec-annex-d-ssr]] leaves out: props declarations with a rest property or in the identifier form, objects with an identity, the keys that the implementation reserves, the three forms of a component binding, the identifiers of the instances with their markers, and `$inspect`. The theorems are in `Pkg06Props10Run.lean`, `Pkg06Props10Decl.lean`, `Pkg06Props10Ids.lean`, `Pkg06Props10Parse.lean`, `Pkg06Props10Back.lean`, `Pkg06Props10Inspect.lean` and `Pkg06Props10Client.lean`; `Pkg06Props10Examples.lean` has examples for the hypotheses. `SvelteReactivity/Pkg06Props10.lean` has the theorem about later code. The subcommand `server-props` (`Pkg06Props10Command.lean`) runs the same definitions on a tree given as JSON.

**Definitions.** `Expr` is a small expression language with assignments, objects, calls that log or throw, and both forms of `$inspect`; `ev` evaluates it in a state with variables, objects and a trace of events. `PObj` is a props object, `pget` its [[Get]] and `pkeys` its keys ([[ref:sec-component-props-layers]]). `rDecl` evaluates the props declaration ([[ref:sec-props-rune-server]]), `rId` the declaration of `$props.id()` ([[ref:sec-props-id-server]]), `writeBack` assigns the final values of the bindable props of a child to the bindings of the parent, and `settle` renders the template of an instance until no binding is assigned ([[ref:sec-server-bind-rerender]]). `rNode`, `rFrag` and `rComp` render a template and an instance, `render` a root, and `bodyText` is the HTML text of the output.

**Theorems.**

- `decl_pattern`, `decl_prop`, `Bound.value`, `Bound.null`, `decl_order`, `decl_throws`, `decl_later`, `decl_error`, `decl_rest`, `decl_ident`, `rest_ordinary` ([[ref:props.server.fallback]]): the values of the bindings, the order and the number of the reads and of the evaluations of the fallbacks, the ReferenceError of a fallback that uses a binding that is not initialized yet, and the objects of the rest and identifier forms.
- `server_unique`, `server_recover`, `server_markers`, `mark_ok` ([[ref:props.id.server-unique]]): distinct values, and their recovery from the parsed HTML text, or from its tokens for every element name, for every accepted `idPrefix` without U+0000 and U+000D, with which the result is implementation-defined.
- `server_id`, `server_id_kept`, `Client.client_id_string` ([[ref:props.id.string]]); `Client.hydrated_id` ([[ref:props.id.hydration]]), on the hydration model of `Pkg18SsrHydration05.lean`.
- `server_writeback`, `final_values`, `bound_slot`, `local_assign`, `assigned_member`, `assigned_function`, `server_writeback_vars`, `child_keeps`, `rerender`, `kept`, `last_consistent` ([[ref:bindable.server.writeback]]).
- `with_dev`, `with_not_copied`, `plain_dev`, `inspect_prod`, `production` and `SvelteReactivity.Pkg06Props10.server_with_once` ([[ref:inspect.server.with]]).

### Simplifications {#sec-annex-d-ssr-pkg-06-props-10-simplifications}

- Values are `undefined`, `null`, Booleans, natural Numbers, Strings, references to objects with data properties, and an opaque function for a snippet. Objects have no prototype: `Object.prototype` members that a pattern or a rest object would inherit are not modelled.
- Integer-like keys keep their place in the order of the keys, which is implementation-defined for a props object.
- Templates have texts, elements without attributes, if blocks and component elements. The content of a component element gives the prop `children` and is not rendered.
- The number of renderings of a template is bounded (`Cfg.fuel`); the theorems are about renders that complete. Rendering again when the value of a binding is still `undefined` after its assignment is implementation-defined; the model does so, and a function binding whose setter leaves the value `undefined` never completes.
- `server_recover` is about elements with the names of [[ref:sec-annex-d-ssr-parse]] that are neither void nor raw text elements; `server_markers` has any name of such an element, and speaks about the tokens of the tokenizer and not about the tree.
- `props.id.hydration` is proved on the templates of `Pkg18SsrHydration05.lean`, which have no props; the two models share the form of the identifiers, not their code.

## Scheduling functions on the server {#sec-annex-d-ssr-pkg-07-reactivity-10}

`Pkg07Reactivity10.lean`, `Pkg07Reactivity10Inv.lean`, `Pkg07Reactivity10Reqs.lean`, `Pkg07Reactivity10Command.lean`, `Pkg07Reactivity10Examples.lean`, `Pkg07Reactivity10Axioms.lean` (namespace `SvelteSSR.Pkg07Reactivity10`).

**Definitions.** `exports` is the table of the functions that `svelte` exports on the server: `flushSync` has an empty body, `untrack` calls its argument, `tick` and `settled` are async functions with an empty body, and `getAbortSignal` looks for a rendering in the chain of the current component contexts. `Fn.invoke` calls any of them. `Exp` is the code of modules and components: it calls the exports, writes variables, throws and catches, instantiates components and boundaries, renders other components synchronously or not, with `onDestroy` callbacks, and waits for promises. An exception of waiting work goes to the innermost boundary around it, whose `failed` snippet replaces the content (`St.failJob`), or makes the rendering fail; an exception in replaced content is ignored. `Exp.eval` evaluates it with the global context variable, the controllers of the renderings, the promises and the waiting work, as the server runtime does. Its argument `o` is the rendering to which the code belongs, or none; it is known from the program and does not decide what the exports do. `run` is a server: any sequence of code outside renderings, waiting work that goes on, promises that settle, and awaited renderings that end.

**Theorems.**

- `flushSync_nothing`, `flushSync_undefined`: [[ref:reactivity.server.flushsync]].
- `untrack_calls`: [[ref:reactivity.server.untrack]].
- `run_plain`: a server on which every `flushSync()` is replaced by undefined and every `untrack(() => fn)` by `fn` goes through the same states ([[ref:reactivity.server.flushsync]], [[ref:reactivity.server.untrack]]).
- `call_recorded`: every call of these functions adds its result to the log, so the theorems about the entries of the log are about all calls.
- `tick_settled_promise`, `tick_settled_then`: [[ref:reactivity.server.tick]], [[ref:reactivity.server.settled]].
- `abort_signal_returns`, `abort_signal_inside`, `abort_signal_outside`, `abort_signal_same`, `abort_signal_then`: [[ref:reactivity.server.abort-signal]].
- `eval_good`, `run_good`: the invariant; the chain of contexts always leads to the rendering of the code that runs.
- `react_run`: the states that the executable computes are states of `run`.

**Simplifications.** The HTML of the renderings is not in this model (see [[ref:sec-annex-d-ssr]]). The `onDestroy` callbacks of a rendering are one piece of code, whatever part of the rendering was reached; their registration and order are not modelled. Which of several exceptions a boundary handles, and when, is that of the order of the happenings, not of the document. When a failed rendering ends while other work of it waits is left open: it is any later happening. The context is restored after every await, also in the rest of the statement and when an expression suspends again, as the specification requires; the reference does not always do so (Annex F). Whether `flushSync(fn)` calls `fn` is a parameter (Annex E). The abort reason is not modelled.

The generator `tools/lean-packages/07-reactivity-10.js` compares the model (`svelte-model pkg-07-reactivity-10`) with the reference.

## Snippets created with `createRawSnippet` {#sec-annex-d-ssr-pkg-10-template-tags-10}

The modules `SvelteSSR/Pkg10TemplateTags10*.lean` (package 10-template-tags-10) are about raw snippets in the components that render them: on the client after any number of updates, on the server, and in hydration. The expressions, scopes and parameters are those of [[ref:sec-annex-d-render-pkg-10-template-tags-06]]; HTML is parsed by `parseHtml` ([[ref:sec-annex-d-ssr-parse]]). The subcommand `raw-snippets` runs the definitions on the abstract syntax of a component.

**Definitions.**

- `RawFn`: the function given to `createRawSnippet`. It gets its getters and gives an object with `render` and maybe `setup`; `setup` gets the element, may change it, creates effects and may return a function.
- `getters`, `getterScope`: one function for each argument, which evaluates the argument in the scope of the render tag with the values that the state has at the time of the call.
- `rawNew`: RenderRawSnippet ([[ref:sec-renderrawsnippet]]). `Ev` are the events: the calls of the function, of `render` and of `setup`, the warning, the insertion or the adoption of the element, the runs of the effects, and the calls of the returned functions.
- `mountC`, `flushC`, `Reach`: a mount or a hydration, a flush for new values of the state, and the runs made of them; `unmountC`: the unmount ([[ref:sec-term-unmount]]). The blocks are updated first ([[ref:sec-updatebranchslot]]: new content is created, then the old content is destroyed), then the effects run. `Frag`, `Flushed` are places of a template in an instance.
- `sL`: the server output. `number` gives its nodes identities, which stand for the nodes that the browser makes.

**Theorems.**

- `raw_tag`, `raw_inserted` ([[ref:snippet.raw.render]]): the element of the trimmed HTML is at the position of the render tag, at any depth. `mounted_tag`, `flushed_tag`: it was made for the arguments of this tag, with the state of the mount or flush that rendered it.
- `raw_getters`, `effect_reads`, `effect_reruns`, `getter_effect` ([[ref:snippet.raw.getters]]): an effect of `setup` that calls a getter runs again when what the argument reads changes.
- `raw_events`, `raw_setup`, `flush_each`, `silent` ([[ref:snippet.raw.setup]]); `torn_down`, `raw_removed`, `unmounted` ([[ref:snippet.raw.teardown]]): the events about a rendered raw snippet in the whole run are exactly its creation, the runs of its effects, and its destruction, each once and in this order.
- `render_once`, `raw_kept` ([[ref:snippet.raw.not-reactive]]): updates of the arguments are inputs of this model.
- `single_element` ([[ref:snippet.raw.single-element]]).
- `server_raw`, `server_tag`, `server_events`, `server_client` ([[ref:snippet.raw.server]]).
- `adopt_order`, `hydrated`, `hydrate_same`, `hydrate_no_mismatch` ([[ref:snippet.raw.hydrate]]).

**Simplifications.**

- The theorems about runs are about those that complete. An exception ends a run.
- Templates have texts, elements, if blocks, each blocks without a key, render tags, and snippet blocks at the top level. The state is that of the instance script. There are no declaration tags, transitions or components.
- The functions of a raw snippet are computations that read signals and give what they do as a value: what they log, how they change the element, and the effects that they create. They do not write state. The element is changed by functions on its content.
- A flush has one round of effects, since effects write no state. Effects are compared by the values that they read.
- The teardown function of a raw snippet runs after those of its effects.
- HTML is what `parseHtml` accepts ([[ref:sec-annex-d-ssr-parse]]). Custom renderers are left out.
- In hydration, the nodes of the server output are grouped by the block that they belong to, instead of being delimited by markers; mismatches are not recovered.

## Directives on the server and in hydration (package 14-element-directives-10) {#sec-annex-d-ssr-pkg-14-element-directives-10}

`SvelteSSR/Pkg14ElementDirectives10*.lean`, subcommands `directives-server` and `directives-hydrate`, generated tests `90-formal-pkg-14-element-directives-10`.

**Definitions.**

| Lean | Specification |
|---|---|
| `Orc` | what the renderer takes from ECMAScript: evaluation with state and exceptions, own properties, conversions |
| `It`, `Pr`, `Nd`, `Prog` | items of start tags and of component tags, with their expressions (also those of `use:` directives and attach tags), nodes, programs |
| `evalTag`, `attrsOut` | the evaluation of a start tag, with the merged object of its attributes and spread objects, which have String and Symbol keys, and its attributes |
| `styleText` | the text of the `style` attribute of an element with `style:` directives (style.server); the class text is `toClass` of package 14-element-directives-03 |
| `render`, `renderHtml` | the nodes and the text of the `body` |
| `Hyd.srv`, `Hyd.serve`, `Hyd.docOf` | the server output of a template of package 14-element-directives-09, and the document that the HTML parser makes of it, with numbered elements |
| `Hyd.hy`, `Hyd.hydratePage`, `Hyd.hydrateRun` | hydration, which claims the elements of the document, the flush and the later changes |

**Theorems.**

- `server_directives`, `server_props`, `server_evaluates` ([[ref:use.server]], [[ref:attach.server]]): rendering is the same, also in its effects and exceptions, as without the `use:` directives and attach tags, and none of their expressions is evaluated.
- `server_symbols`, `server_symbols_none` ([[ref:attach.key.server]]).
- `server_class` ([[ref:class.server]]), `server_style` with `style_text` ([[ref:style.server]]): what the HTML tokenizer reads in the start tag of each element of the output; `evalTag_values`: the values are those of the expressions, and the base is the last `class` or `style` of the merged object, also with spread attributes (`lastOf_some`); `server_parse`: the same for the elements of the parsed document.
- `Hyd.hydrated` ([[ref:use.hydrate]], [[ref:attach.hydrate]]): whenever hydration succeeds, the page is that of a mount with the elements of the document, in document order, in place of the created ones, with the same log, after the hydration, after any changes and after the unmount. `Hyd.hydrate_calls`: the calls get elements that were in the document. `Hyd.hydrates`: hydration of the server output succeeds, also when texts and attributes differ.

**Simplifications.**

- A property `class` or `style` of an attribute or a spread object in another case (`CLASS`) is dropped; the boolean attributes are those that the tests use; reading the properties of a spread object has no effects (no getters or proxies). The expression of a key block is not evaluated on the server. Await blocks, boundaries, snippets with parameters and HTML tags are not modelled.
- A function that is the `class` or `style` of a spread object is converted like another value, also on an element without directives. Two names of a merged object that differ in case only are one attribute.
- `server_style` assumes a base with closed comments, strings, URLs and blocks, and directive values without declaration-list syntax. The text form `name:value;` is that of the reference; only what it parses to is specified.
- The hydration markers of the model are one opening and one closing comment for a block or component, and a comment before each branch. Text nodes have no identity here (package 18-ssr-hydration-05). A mismatch gives no page ([[ref:sec-hydration-mismatch]]).
- `Hyd.hydrates` is about documents that the parsing model covers (`wfList`), which has no `p` elements, for example; `Hyd.hydrated` is about every document.
- In hydration the attachments of a spread attribute and the `use:` directives and attach tags of one element are all applied before or all after the content of the element. So an element with both kinds is covered only if there is no other host in its content.

## Components at the entry points {#sec-annex-d-ssr-pkg-15-components-11}

The modules `SvelteSSR/Pkg15Components11*.lean` (package 15-components-11) run one component program at every entry point: with `mount` and `hydrate` ([[ref:sec-mount-functions]]) on the client and with `render` ([[ref:sec-rendercomponent]]) on the server. The component contexts are those of `SvelteRender/Pkg15Components06.lean`. The subcommand `component-entries` runs `run`, `play` and `renderOf` on the programs of the generated tests.

**Definitions.**

- `Code` has the scripts, templates and components: calls of the context functions, `onMount`, `onDestroy` and `$effect`, of `mount`, `hydrate`, `unmount` and `render` with the `context` option, static and dynamic component elements, and wrapper functions (`wrap w c`, [[ref:component.function.wrapper]]). The value of a dynamic component name expression depends on the number of its evaluations.
- `run srv` executes code on the server or on the client. `enter` makes a new component context, `openT` the root context of a tree, and `openI` that of an instance. `calls` runs the `onDestroy` callbacks of a render.
- `Code.Reaches` says that a server rendering reaches a call of `mount`, `hydrate` or `unmount` outside of a `try` statement, also in an `onDestroy` callback; every value of a dynamic component element must then reach one.
- A page (`Page`) has the mounted trees. `step` performs a flush, a write of a state variable, or `unmount`; `play` performs a list of events. `life` gives the observations after a call and events: the log, the HTML in the targets and the bound instances. `renderOf` gives the end of a `render` call and its log with the HTML.
- `view` is the list of the entries that the current component context sees, and `Good` says that the current context exists and that parents are older than their children.
- `Code.simp` removes the wrappers that only call their component. `CSim` and `SRel` relate two states that look alike from the current context, whatever other contexts exist (`Pkg15Components11Contexts.lean`, `Pkg15Components11Sim.lean`).
- A `Frame` is a set of contexts that the context functions keep (`Pkg15Components11Frame.lean`): `keyFrame k v` has the contexts that see `k` with the value `v`, and `mapFrame n m` the contexts other than `n`, while the map of `n` is `m`.

**Theorems.** `run_sim` and `play_sim` prove that related states and programs that are equal up to such wrappers have equal observations. `depends_on_visible` is the consequence for all reachable states: what a component does depends only on the entries that are visible where it is called, the state of the modules, and its props. `run_frame` and `play_frame` prove for every frame what code and the later life of a page keep. `run_good` proves that `Good` holds in every state that code reaches from a state where it holds.

- `onMount_never_called`, `onMount_does_nothing`, `render_strip`: [[ref:lifecycle.onmount.server]].
- `server_api`, `server_error`, `render_fails`, `server_api_never_returns`: [[ref:component.mount.server]].
- `name_evaluated_once`, `dynamic_server`: [[ref:component.dynamic.server]]. The reference implementation evaluates the expression twice if its value is not nullish ([[ref:sec-annex-f-dynamic-component-server-twice]]).
- `option_only`, `option_as_ancestor`, `given_map_unchanged`: [[ref:context.mount-option]].
- `wrapper_behaves`, `wrapper_as_ancestor`, `wrapper_context`, `wrapper_context_life`: [[ref:component.function.wrapper]].

**Simplifications.**

- Component trees are finite, and an instance has one prop `p`. Expressions are sums of Numbers, state variables of a module and the prop.
- The only exception is that of `mount`, `hydrate` and `unmount` on the server. A context function outside of a component gives an error value in the log.
- `hydrate` has the steps of `mount` for the component; the adoption of the nodes is in the hydration modules. As code, `unmount` is applied to an object that is no root; the unmounting of the mounted trees is an event. `render` in code for the client does nothing.
- A dynamic component element on the client keeps its first component ([[ref:sec-annex-d-render-pkg-15-components-10]] has the change). Calling undefined or null does nothing.
- Callbacks that a wrapper function registers, and context that it leaves to later siblings of a component element, follow the reference; they are implementation-defined and not tested.
- `wrapper_context` is about components that do not set the key themselves and create no trees with a `context` option (`wrapper_as_ancestor` has no such condition), and about results for the key during the call and until an `unmount`: `onDestroy` callbacks run where another component context, or none, is current.

## svelte:element on the server and its hydration {#sec-annex-d-lean-pkg-16-special-elements-10}

The modules `SvelteSSR/Pkg16SpecialElements10*.lean` (package 16-special-elements-10) complete [[ref:sec-annex-d-ssr-render]] for a `svelte:element` ([[ref:sec-svelte-element-server]], [[ref:sec-svelte-element-hydration]]). `svelte-model svelte-element-server` and `svelte-model svelte-element-hydrate` run the definitions; `tools/lean-packages/16-special-elements-10.js` generates `90-formal-pkg-16-special-elements-10` from them.

**Definitions.**

- `dList`, `dNode` and `dRender` are the server rendering of the core language with the check of the tag name, the content of a void element left out, and the nesting check of development mode: they have the stack of the open elements and give the nodes and the reports (`Rep`: child, parent or ancestor). `serX` serializes the nodes; the content of `title` and `textarea` is their escaped text (`textL`; the text of an HTML tag is that of its parsed markup). `outerL` is the HTML fragment serialization algorithm, for the client.
- `reportsOf` are the reports that an output tree has: `checks` for each element and the elements around it (`elemsL`).
- `parseX` is the HTML parser of [[ref:sec-annex-d-ssr-render]] with the RCDATA state of the HTML standard for `title` and `textarea`.
- `Hyd.DTm` is a template with `svelte:element`s, their attributes, actions, attachments and `bind:this`. `Hyd.low` translates it, with the tags of one side, to the hydration model of [[ref:sec-annex-d-ssr-pkg-18-05]]; `Hyd.renderD`, `Hyd.hydrateD`, `Hyd.mountD` and `Hyd.flushD` are server rendering, hydration, mount and the flush, and `Hyd.refOf` the variable of a `bind:this`.

**Theorems.**

- `dRender_law`: a property that the constructs of a template keep holds for every successful rendering. `reports_tree` and `reports_iff` ([[ref:svelte-element.server.placement-dev]]) and `names_valid` ([[ref:svelte-element.server.invalid-tag]]) are instances.
- `dynamic_text`, `dynamic_ok`, `dynamic_void`, `dynamic_falsy` ([[ref:svelte-element.server]], [[ref:svelte-element.void]]): the output of one `svelte:element`. `client_void`: the HTML serialization on the client, for an HTML element other than `command`; `client_void_shown`: for `command` and in other namespaces the content is in it. `dynamic_bad`, `fragment_bad`: the exception for an invalid tag.
- `rcdata_context`, `parse_rcdata`, `rcdata` ([[ref:svelte-element.server.rcdata]]): the parser reads the text of a `title` or `textarea` as that of the element of the client, for every content; `dList_mount` and `dRender_mount` give the equality of the texts. `parseX_eq`: the parser agrees with that of the round trip theorems on every input without these elements.
- `Hyd.hydrate_element`, `Hyd.hydrate_one`, `Hyd.applyAll_same` ([[ref:svelte-element.hydrate]]): hydration claims the elements, repairs them, gives the DOM of a mount, and runs the directives with the claimed elements.
- `dRender_plain`: without `svelte:element` and `{@html}`, `dRender` gives the nodes of `sRender`, to which `ssr_render` and `ssr_parse` apply.

**Simplifications.** A report is the pair of names, without its message and the `script` element in the head; the reports of content that a boundary discards are discarded. In production mode a truthy tag that is no String is converted to a String (Annex E). `parseX` has the tree construction of `parseHtml`; a `title` in foreign content is an ordinary element. In the templates of `Hyd`, regular elements have no attributes and the content of a void element is not rendered; where the tag is falsy on one side only, which Annex E leaves open, the model replaces the content of the block.

## State on the server (package 04-state-12) {#sec-annex-d-ssr-pkg-04-state-12}

The files `SvelteSSR/Pkg04State12*.lean` (namespace `SvelteSSR.Pkg04State12`) prove [[ref:state.server.value]], [[ref:state.server.mutation-before-render]], [[ref:state.field.server]], [[ref:state.snapshot.server-declaration]] and [[ref:state.eager.server]]. The command `pkg-04-state-12-server` of `svelte-model` runs the definitions of the theorems. `Pkg04State12Axioms.lean` audits the theorems, and `Pkg04State12Examples.lean` has runs checked at build time.

**Definitions.** `Exp` is a language with variables, functions, objects, arrays, classes and the rune calls `$state`, `$state.raw`, `$state.eager` and `$state.snapshot` at any position. `eval` evaluates it on a memory of variables and objects (`S`) and records every write in a trace (`Ev`). `clone` and `snapshot` are Clone and Snapshot ([[ref:sec-snapshot-clone]], [[ref:sec-snapshot]]). `render` renders a template, and `component` the script and then the template. `Exp.erase` replaces `$state(e)`, `$state.raw(e)` and `$state.eager(e)` by `e`. `lastCell` and `lastProp` are the last writes of a trace.

**Theorems.**

- `component_erase`, `server_value`, `eager_server`, `field_server`: a component renders the same as the ordinary program without the runes.
- `eval_rel`, `server_current`, `read_variable`, `read_property`, `read_after_put`: in every run, a variable or property holds the value written to it last.
- `render_once`, `render_if`, `render_each`: template expressions are evaluated once, in document order (`Path`): those of one branch of an if block, and those of the body of an each block once for each item.
- `mutation_before_render`: the template sees all that the script has written.
- `snapshot_spec`, `snapshot_declaration`, `snapshot_keeps`: a snapshot, also as the initializer of a declaration, is a new object with the values of its time, which later writes to the original do not change; the warning is emitted if and only if it is enabled and a value could not be cloned.
- `snapshot_total`: Snapshot gives a result for every value of a memory without dangling references.

**Simplifications.** There are no exceptions. The template has text, expression tags, elements with attributes, if blocks and each blocks over arrays, `null` and `undefined`, without index and key; the items of an each block are the elements that the array has when the block is reached. A program that the model does not describe has no result: an undeclared name, a property of a value that is no object, a hole in an array, an assignment to the length of an array, or recursion deeper than the bound. A snapshot has no Map, Set, Date, EventTarget or `toJSON`. The code of a class uses `this` and its parameter only. A private name is a property whose key begins with `#`. State is given back as the value itself, not as a proxy (implementation-defined, [[ref:sec-annex-e-04-state]]).

**Generated tests.** The generator of [[ref:sec-annex-d-async-pkg-04-state-12]] writes 6 tests from this command, which compare the HTML of a server render. `server-snapshot-declaration` is an expected failure ([[ref:sec-annex-f-snapshot-server]]).

## The HTML tag {#sec-annex-d-ssr-pkg-10-template-tags-13}

The modules `SvelteSSR/Pkg10TemplateTags13*.lean` (package 10-template-tags-13) are about the HTML tag ([[ref:sec-html-tag]]) on the client, on the server and in hydration, with parsed markup. The subcommand `html-tag` runs the definitions on the abstract syntax of components.

**Definitions.**

- `Parser`: the HTML fragment parsing algorithm, an oracle of the context element and the String. `D`: DOM nodes with identities and the "already started" flag. `setInner`: `innerHTML`, which sets the flag; `inserted`: an insertion into the document, which runs the `script` elements without it.
- `runTag`: one run of the effect of [[ref:sec-renderhtmltag]], step by step, on the list of the children of the parent.
- `T`: templates; `mL` and `uL`: mount and update, in which every HTML tag runs `runTag`; `editL`: other code sets the children of the parent of a sole tag. `viewL`: what a template shows, with an HTML tag as the parsed nodes of its String.
- `srvL`, `out`: the server output and its text. `hydL`: hydration, with a digest of the server value in the marker of a tag.
- `lowerF`: the lowering from the abstract syntax, with the namespace of a fragment, white space processing and `svelte-ignore` comments of the existing models; `container`, `soleTag` and `covered` decide the context, whether a tag is sole, and whether a comment covers it.

**Theorems.** They hold for every template, every place in it, all values and all answers of the parser.

- `runTag_eq`, `runTag_sole`: a run of the effect on any list of children ([[ref:html-tag.siblings]], [[ref:html-tag.update]], [[ref:html-tag.only-child]]).
- `dom_view`, `inserted_nodes`, `sole_nodes`: the DOM after a mount and any updates ([[ref:html-tag.insert]], [[ref:html-tag.nullish]], [[ref:html-tag.tostring]], [[ref:html-tag.siblings]]).
- `update_any`: what an update does to every tag after any operations, also after other code changed the children of the parent of a sole tag ([[ref:html-tag.update]], [[ref:html-tag.only-child]]).
- `lower_element`, `async_iff`: when a tag is sole ([[ref:html-tag.only-child]]). `lower_tag`, `svg_content`, `mathml_content`, `block_content`, `root_content`, `namespace_elements`: the container of a tag ([[ref:html-tag.namespace]]).
- `fragment_dom`, `fragment_namespace`, `sole_dom`: from the abstract syntax to the DOM after a mount and any updates: in which context the markup of a tag was parsed, and the namespace of the inserted elements ([[ref:html-tag.only-child]], [[ref:html-tag.namespace]]).
- `runTag_ran`, `mountL_ran`, `updateL_ran`, `no_script_runs`: [[ref:html-tag.scripts]].
- `server_tag`, `server_sole`: [[ref:html-tag.server]].
- `hydrateL_ok`, `warning_emitted`, `warning_ignored`, `covered_iff`: [[ref:html-tag.hydrate.warning]].

**Simplifications.**

- Templates have texts, elements with static attributes, `svelte:element`, if blocks and components without props. There are no `{#each}`, `{#key}` and `{#await}` blocks, no snippets and no `svelte:head`. The elements `script`, `style`, `textarea`, `title`, `select`, `option` and `noscript` are not lowered.
- Every update runs the effects of all HTML tags. An implementation runs only those whose dependencies changed; the two differ only for a value that is not strictly equal to itself (`NaN`).
- What the static analysis says about `await` and asynchronous bindings is an argument (`Facts`), and an asynchronous tag is shown with its settled value.
- ToString of a value does not change during a run, except for `update_any`, which does not need it. `TrustedHTML` objects are not modelled. A Symbol is an exception on both sides.
- That an element of the namespace of the context is created in foreign content (`Foreign`) is the rule of the HTML standard, without the start tags that leave foreign content and without integration points as the context ([[ref:sec-html-tag-foreign-content]]).
- Hydration starts from the server output as data; its markup is parsed in the context of the tag. The digest in the marker distinguishes all values. An empty client value keeps the server nodes and gives no warning, which is implementation-defined; a block with another branch is created again.

## Server rendering of select, option and textarea {#sec-annex-d-ssr-pkg-02-14}

`Pkg02Markup14.lean` and `Pkg02Markup14{Command,Examples,Axioms}.lean`; command `form-ssr`; generator `tools/lean-packages/02-markup-14.js`.

**Definitions.** The renderer is `bssr` of package 11-bindings-04. `areaNode` turns the content of a `textarea` into its value with the function `lower` that the client uses. `optionText` decodes the source text of an `option` and processes its white space. `ReadsAs` says that a text is the escaped and guarded String of a value and that the HTML tokenizer and the rule for a leading line feed give the value back.

**Theorems.** `area_attribute` and `area_content` ([[ref:html.textarea.server]]), `area_default_value` ([[ref:html.textarea.server-default-value]]), `select_value` and `select_without_value` ([[ref:html.select.server]]), `select_default` ([[ref:html.select.default-value]]), and `option_attribute`, `option_expression` and `option_text` ([[ref:html.select.server-compare]]) hold for every start tag without a binding in which the attribute in question is given once, next to any other attributes and spread attributes.

**Simplifications.** The table of named character references is a parameter. The source text of an `option` is one text node without comments.

## Boundaries in server rendering and hydration {#sec-annex-d-lean-pkg-16-special-elements-14}

The modules `SvelteSSR/Pkg16SpecialElements14*.lean` (package 16-special-elements-14) model `<svelte:boundary>` in server rendering ([[ref:sec-svelte-boundary-server]]) and in hydration ([[ref:sec-svelte-boundary-hydration]]). `svelte-model pkg-16-special-elements-14` runs the definitions below; `tools/lean-packages/16-special-elements-14.js` generates `90-formal-pkg-16-special-elements-14` from it.

**Definitions.**

- `Host` is what JavaScript and the implementation provide: evaluation of expressions, text, thenables, calls of `onerror`, runtime errors, and the serialization of the value in the marker of a `failed` snippet.
- `T` is a template on the server: text, expression tags and `{#if}` blocks (awaited or not), elements, `svelte:head`, `title`, components with a script, and boundaries. `create` runs it from top to bottom, and `collect` waits for its asynchronous work in document order. `handled` is the handling of an exception, with `transformError`; `render` composes head and body.
- `sem` is the result of both parts, and `In` the way of an exception from a part of a template up to a template around it, through boundaries that do not handle it.
- `C` is a template on the client and `Inst` an instance of it. `mk` creates it and `claim` hydrates it over any list of server nodes, with a result (`Claim`) that is an instance, a mismatch or a user exception. `St` is what a boundary shows and the task that it still has.
- `round` performs the tasks of an instance; microtasks and `flushSync()` are rounds (`drain`), `settle` settles promises, and `hydrate` is the algorithm of [[ref:sec-hydrate]].
- `asks` lists the calls of `onerror` that hydrated `failed` snippets still ask for, and `calls` those in a log.

**Theorems.**

- `content_output`, `content_in_place` ([[ref:svelte-boundary.server.content]]); `pending_output`, `pending_content` ([[ref:svelte-boundary.server.pending]]); `pending_nullish` ([[ref:svelte-boundary.server.pending-nullish]]).
- `no_failed`, `no_failed_render` ([[ref:svelte-boundary.server.no-failed]]); `nested` ([[ref:svelte-boundary.server.nested]]); `default_rethrow` ([[ref:svelte-boundary.server.default-rethrow]]).
- `failed_shown`, `content_discarded`, `onerror_unused` ([[ref:svelte-boundary.server.failed]]); `failed_head` ([[ref:svelte-boundary.server.failed-head]]); `failed_throws`, `failed_throws_outer`, `failed_throws_render` ([[ref:svelte-boundary.server.failed-throws]]).
- `transform_throws`, `transform_throws_silent`, `transform_throws_outer`, `transform_throws_render` ([[ref:svelte-boundary.server.transform-throws]]); `transform_promise` ([[ref:svelte-boundary.server.transform-promise]]).
- `failed_onerror`, `failed_onerror_or_destroyed`, `failed_onerror_once`, `claim_failed` ([[ref:svelte-boundary.hydrate.failed-onerror]]): the call is made once, in the first microtask or flush after `hydrate`, unless a boundary around it takes an exception before and destroys the boundary (`Safe`). Without this condition, a boundary that is still there after them has made its call.
- `mismatch`, `user_exception` ([[ref:svelte-boundary.hydrate.mismatch]]).
- `claim_pending`, `claim_old`, `load_step`, `apart_step`, `pending_ready`, `pending_shown` ([[ref:svelte-boundary.hydrate.pending]]).

**Simplifications.** The names of variables are different everywhere, so a snippet uses the environment at its boundary. The values of the properties of a boundary do not change on the client, and `transformError` returns no thenable there ([[ref:sec-annex-d-lean-pkg-16-special-elements-12]] has both). Calls of a reset function after hydration are not modelled. Every difference in structure is a mismatch in `claim`; which ones are is implementation-defined. The log of `collect` has the work that decides how the render ends, in document order; the tests do not compare the order of other concurrent work. The value of an exception that `JSON.stringify` cannot serialize is left to the host.

**Generated tests.** 29 tests: programs for each requirement, and random programs for server rendering and hydration. The random programs have no exceptions of `onerror` except where no task is queued after it ([[ref:sec-annex-f-boundary-task-lost]]).

## The Svelte 4 component API in the server build (package 91-annex-b-legacy-15) {#sec-annex-d-ssr-legacy-component-api}

Files `SvelteSSR/Pkg91AnnexBLegacy15*.lean`; namespace `SvelteSSR.Pkg91AnnexBLegacy15`; subcommand `legacy-render`; generator `tools/lean-packages/91-annex-b-legacy-15.js`; tests `tests/suite/90-formal-pkg-91-annex-b-legacy-15`.

**Model.** Components, contexts, boundaries, hydratable values and RenderInstance are those of package 18-ssr-hydration-02. An `App` is a root component whose script may also have `await p` for a promise of the program; `App.at` is the component that it stands for once promises have settled, and `waitsFor` the promise for which its rendering waits. `renderCsp` is RenderComponent with the `csp` option, and `perform` one rendering. A server (`Srv`) has the state of the modules, the promises and the objects that calls returned; an operation (`Op`) is a call of `render` of `svelte/server`, of the static method `render` of a component with `componentApi: 4` or of a constructor returned by `asClassComponent` (`Kind`), a read of `html`, `head` or `css`, a call of `then`, an `await`, or the settling of a promise. `run` executes a program of operations, and the log has what it observes. `Export.call` is the server build of the functions of `svelte/legacy`.

**Theorems.**

- `static_reads`, `static_obj`, `static_props`, `static_context`, `reads_one_render`: what the objects of both static methods give, in every later state of every program.
- `as_class_css`, `as_class_then`, `as_class_then_fails`, `as_class_then_quiet`: `css`, and `then` without asynchronous work.
- `as_class_csp_invalid`, `as_class_transform`, `as_class_hashes`: the options `csp` and `transformError`.
- `then_async`, `as_class_then_async`, `complete_final`, `waitsFor_awaits`: in async mode, `then` waits for the complete rendering and calls one function, once. They follow from an invariant of all programs (`run_inv`).
- `v4_then`, `v4_then_async`: `then` of the objects of `componentApi: 4`.
- `as_class_then_same`: in async mode, for a component without asynchronous work whose render does not depend on module variables, every read and every call of `then` of every program gives the same output.
- `quiet_modes`: a component without `await` and `hydratable` renders the same in both modes.
- `stubs_do_nothing`, `stubs_replaced`: the event helpers on the server.

**Simplifications.** `await` occurs only in the script of the root, as `const v = await p`, and the template begins with something that reads the first awaited value, so a synchronous read throws `await_invalid`. When both the script and template content that does not depend on it fail, the model reports the failure of the script; which one is reported is implementation-defined ([[ref:sec-annex-e-async-list]]), and the tests avoid it. What a script did before the promise for which it waits is not visible until the rendering goes on. The functions given to `then` are called as soon as the rendering completes, without a microtask in between, and what they return is not modelled. `idPrefix` and development mode are not modelled. Whether `then` throws or calls `onrejected` when a render fails without async mode is a parameter (`Host.thenThrows`), because it is implementation-defined ([[ref:legacy.api.render]]). The static method of `componentApi: 4` passes only `context`, as [[ref:legacy.api.v4.server-render]] names no other option. That awaiting an object calls its `then` is part of the model.

## Server output and hydration of elements {#sec-annex-d-ssr-pkg-02-15}

`Pkg02Markup15.lean` and `Pkg02Markup15{Attrs,Nodes,Hydrate,Warn,Ignore,Dev,Command,Examples,Axioms}.lean`; commands `markup-server-hydrate`, `ignore-flags` and `placement-ssr-dev`; generator `tools/lean-packages/02-markup-15.js`.

**Definitions.** A template (`Nd`) has comments, text runs, elements with attributes, spread attributes and directives without server output, `{@html}` tags and `{#if}` blocks. `sL` is its server output as a tree and `out` the text of that tree; `tagAttrs` writes the attributes of a start tag one by one (`emitP`), or those of the merged object (`emitM`). `loadL` is the DOM that the host makes of the tree, with an identity and the form state (`Pkg11Bindings05.El`) of each element. `hydrate` adopts it with the values of the client, and records each adopted element and HTML tag with the directives that it applies and the codes of the `svelte-ignore` comments that apply; `warnings` are the runtime warnings. `Dev.render` adds the `script` elements of the reports of [[ref:sec-annex-d-lean-pkg-16-special-elements-10]] to the head output. `SerializeAttribute`, `Writes`, `WritesKey`, `Omitted`, `Controlled`, `Differs`, `Meets` and `Violation` state the clauses without the functions.

`caseNs` says for which elements attribute names are in lower case: by the classification of the element, not by its namespace.

**Theorems.** `serialize` (dynamic attributes), `serialize_static` (the text of a static one), `piece` and `spread_text` ([[ref:attr.server.serialize]], [[ref:attr.server.spread]]): one piece of text for each attribute in source order, or for each key of the merged object. `boolean_iff`, `boolean_static`, `boolean_custom`, `boolean_spread` and `boolean_client`, which compares with the client DOM of `Pkg02Markup09` ([[ref:attr.server.boolean]]). `spread_keys` ([[ref:attr.server.spread]]). `default_value`, `default_other` and `default_value_spread` ([[ref:attr.server.default-value]]). `text_server` ([[ref:markup.expression-tag.server]]), `element_server` and `noscript_server` ([[ref:markup.element.server]]), `raw_server` for the HTML namespace and `raw_server_foreign` for SVG and MathML, where the text is escaped and the tokenizer gives it back ([[ref:markup.element.server-raw]]), `ns_case` and `ns_case_spread` ([[ref:ns.server-case]]). `hyd_fine`: hydration of the server output claims all of it without a mismatch if the `{#if}` blocks outside `noscript` take the same branches; `noscript_hydrate` ([[ref:markup.element.noscript-hydrate]]). `input_defaults`, `input_keeps` and `textarea_text` ([[ref:attr.runtime.hydration-remove-defaults]]). `adopted_iff`, `src_warning` and `src_warning_each` ([[ref:attr.runtime.hydration-src-warning]]) and `html_warning`; `hydration_ignored`, `snapshot_ignored`, `mutation_ignored`, `binding_ignored`, `non_reactive_ignored`, `loss_ignored`, `for_loss_ignored` and `waterfall_ignored`, one for each runtime warning that a comment can ignore ([[ref:markup.ignore.runtime]]). `placement_dev`, `script_reports` and `placement_prod` ([[ref:html.placement.ssr-dev]]).

**Simplifications.** `class` and `style`, the options that the value or default of a `select` selects, the `defaultValue` of a `textarea` as its content, a `script` or `style` element written in another case, and content of a void element name in another case give a model error. The namespace of each element is part of the template; an `a` or `title` element is classified as SVG exactly in the SVG namespace. A key of a spread attribute with a control character is written, which is implementation-defined ([[ref:attr.server.spread]]). A merged object keeps its keys in the order of insertion (JavaScript puts integer keys first). `loadL` builds the DOM from the tree and not from the text, so it does not have the defect of svelte 5.59.2 that the HTML parser reads the text of a `style` or `script` element in SVG or MathML as markup ([[ref:sec-annex-f-raw-text-foreign]]); a leading line feed of a `pre` or `textarea` and U+000D are not treated. The type that decides the value mode of an input is the one of the server output. Hydration has `{#if}` as its only block, no event handlers, directives only as names, and only its synchronous result; that the default attributes are removed in a later microtask is not modelled, and neither is what follows a mismatch. A nullish `value` of the client is not applied. The URL parser and the value sanitization are oracles. For the six runtime warnings that are not warnings of hydration, the comments that apply are a hypothesis; `flag` computes from them what the compiler passes to the runtime.

## The render result for the whole template language {#sec-annex-d-ssr-pkg-00-15}

`Pkg00Front15.lean` and `Pkg00Front15{Spec,Render,Glue,Sound,Complete,Profile,Total,Parse,Command,Examples,Axioms}.lean`; command `ssr-profile`; generator `tools/lean-packages/00-front-15.js`.

**Definitions.** `Nd` is a node of a template after CleanFragmentNodes, with every construct of the table of [[ref:sec-ssr-construct-output]]: text, `{@html}`, elements and `svelte:element` with attributes, spread attributes, `class:`, `style:` and `bind:` directives and the items that the server ignores, all blocks, all tags, snippets, component elements with bindings, snippets, content and custom properties, `slot` elements, boundaries, `svelte:head`, titles, and the elements without server output. `Prog` has the components, with an injected style sheet or none, and the snippets. JavaScript is a parameter: `Host` gives expressions, scripts, calls, patterns and assignments as computations on an abstract store that can throw; there is one host for each mode, so an `await` expression throws in mode sync and gives the settled value in mode async. Start tags are those of [[ref:sec-annex-d-ssr-pkg-11-04]], with static attributes output as their text (`withStatic`).

`Spec` is what the document specifies, as a relation with one or a few rules for each construct: a step (a fragment, a node, an element, a snippet call, an instance, a template) that starts in a state ends in a state with an output, which is a list of nodes for the body, one for the head and the last title, or with an exception. It has no text, markers, buffers or bounds. `ser` is the HTML of nodes, and `Marks xs ys` says that `ys` is `xs` with additional comments: comments whose data can be written in a comment, and not in the content of a `textarea`, `title`, `script` or `style` element, where the HTML parser reads `<!--` as text. `Is` says that a result has the HTML of the specified nodes as `body`, and as `head` the script of the hydratable values, the head content, the last title and the styles.

`exec` is the renderer that the command runs. It writes text and hydration markers into buffers, renders a template again when a child has assigned one of its bindings, and drops the text of a boundary that failed. `render` applies `Api.renderApi` ([[ref:sec-render]], [[ref:sec-rendercomponent]]) to it.

**Theorems.** All are for every program, host, start of the store, choice of markers with `Markers.Spec` ([[ref:sec-hydration-markers]]), component, props, options and mode.

- `render_profile`: [[ref:conformance.profile.ssr]]. `render` returns an object; if reading it, or awaiting it, gives a result, then `Spec` gives an output for the component, and the result is that output (`Is`). No `onDestroy` callback threw, and a result that is read started no asynchronous work.
- `render_total`: the converse. If `Spec` gives an output, the options are valid, no callback throws and the hydratable values can be serialized, then the object has the result of that output, for every sufficient bound on the nesting of steps. `spec_det`: `Spec` gives at most one result, so the output is determined but for comments (`Is.same`).
- `render_throws`, `render_await_invalid`, `render_error`: the failures. An exception that `Spec` gives is that of the render; asynchronous work makes a synchronous render fail with `await_invalid`, also when a boundary handled the exception; and a JavaScript exception of the render comes from `Spec` or from a callback.
- `render_outcome`: `Spec` leaves no case out. For a host whose operations end with a value or an exception, and that names only snippets and components of the program (`Host.Total`), `Spec` gives every component an output or an exception, unless the renderer meets every bound on nested steps, that is, unless the rendering has no end. A part of the proof is that a start tag reads only values that were asked for (`ran_tag`).
- `Is.parse_body`, `Is.parse_head`: parsing `body`, and `head` after the script, and removing the comments (`clean`, which joins the texts that are then adjacent) gives the specified nodes. The hypothesis (`readL`, `readT`) is on the specified nodes only: they are in the set that the model of the HTML parser can read back, which has no `{@html}` markup.
- `exec_sound` and `exec_complete` are the inductions: the renderer ends with the result of `Spec`, or stops with an error of the model, and it gives every result of `Spec`.

`Pkg00Front15Examples.lean` has components that satisfy the hypotheses: one whose boundary fails and shows its `failed` snippet, one that throws, and one that starts asynchronous work; and it shows that a comment in a `textarea`, or one that ends before its data does, is not an addition that `Marks` allows.

**Simplifications.** The errors of the model are the bound on nested steps, the number of a snippet or component that the program does not have, and what a host reports as outside of it (`render_outcome`). `Spec` and the renderer share the evaluation of start tags, props and scopes (`tag`, `props`, `fragSc`), so the theorems do not compare two versions of these. The template comes after parsing and CleanFragmentNodes, with the scope classes, the style sheets and the answer whether a component element is dynamic. The conversions of values to text and the reading of spread objects have no effects on the store. The expressions of props are evaluated when the props object is made. Asynchronous work is evaluated in document order. The content of a nested `svelte:head` follows that of the outer one; svelte 5.59.2 puts it at the place of the component ([[ref:sec-annex-f-head-nested-server-order]]) and evaluates the `pending` attribute of a boundary twice ([[ref:sec-annex-f-boundary-pending-twice]]), which the tests avoid. Where the document leaves the output open, `Spec` has one choice: the content of a `svelte:element` named `script` or `style` is its text, not escaped, a line feed at the start of the value that begins a `pre` element is protected from the parser, a debug tag logs at its place among the nodes ([[ref:debug.server]]; the reference implementation logs before the nodes that precede the tag in its fragment), and the `failed` property of a boundary is evaluated before its `pending` property, as in the reference implementation. In elements other than `textarea`, `title`, `script` and `style` whose content the HTML parser reads as text, such as `iframe`, the model writes markers. The development-mode reports of misplaced elements ([[ref:html.placement.ssr-dev]]) are not in this model.

## Whole components with all kinds of content blocks (package 00-front-19) {#sec-annex-d-ssr-pkg-front-19}

`SvelteSSR/Pkg00Front19*.lean` extend the components of [[ref:sec-annex-d-ssr-pkg-front-11]] by a template language that is translated to the same machine. The command runs the translated component.

**Definitions.**

- `Sx` and `AppX` are components whose template also has `{#key}`, `<svelte:element>`, `{#snippet}` with parameters, `{@render}`, snippets as props and as component content, `{@const}`, `<svelte:boundary>`, attachments and actions (`Hook`).
- `Sx.lower` translates a template node to one of the machine. A `{#key}` or `<svelte:element>` is a collection with at most one key, which stands for the value of the expression (`Un.app`, `Val.code`); a snippet is an instance at each place that renders it.
- `Alg` is a meaning of the constructs of the machine, and `Sx.sem` the meaning of a template for it, with the scopes and the snippets of the document. `semA` is the meaning for a flush: the DOM, the effects, the instances, the click handlers, the side effects before the user effects, and the turns of the user effects.
- `CreatedX`, `FlushedX`, `RunsX` and `RunsW` say with `semA` what a run does; neither the machine nor the translation occurs in them.

**Theorems.**

- `lower_ok`, `app_ok`: the translation keeps the meaning, for every `Alg`.
- `client_runs`, `client_dom`, `client_batch` ([[ref:conformance.runtime.client]]): the whole trace, if no effect writes; the DOM after each flush that ends, and one batch, for all components.
- `client_all`: the whole trace of every component, also when effects write, is one that `RunsW` allows. `RunsW` keeps the sources that the last run of each user effect saw. A new user effect runs at its turn; another one runs if what it read is stale when the user effects start and at its turn, and only if it is stale at its turn. A flush goes on until nothing waits (`Still`). `flush_still`: after a flush that ends, the document is that of the current sources, and every user effect has run and has read nothing that changed since. `new_runs`: no user effect of new content is left out. `hydrate_all`: the same after hydration.
- `hydrate_runs`, `hydrate_html`, `hydrate_spec` ([[ref:conformance.profile.hydration]]): `hydrate` on the output of `render` with the same props succeeds and gives, for every list of operations, the side effects and, but for comments, the DOM of the mounted component.
- `sem_key`, `dyn_dom`, `dyn_change`, `dyn_toggle`, `sem_const`, `render_dom`, `hook_order`: what the new constructs mean. With another key or element name the content is created anew, and then the old one is destroyed; with the same one it is updated. The attachments and actions of an element have their turns after the effects of its content, those of a `<svelte:element>` before them. `code_inj`: values with the same key are equal.

**Simplifications.** Those of [[ref:sec-annex-d-ssr-pkg-front-11]], so the theorems do not close the two requirements.

- `RunsW` leaves open whether an effect that only a write of the running batch makes dirty runs in that batch or in the next one. `turn_ok` of [[ref:sec-annex-d-ssr-pkg-front-22]] decides it.
- There is no `{#await}`, error in a boundary, `failed` or `pending` ([[ref:sec-annex-d-ssr-pkg-front-26]] has them), and no element binding or `update` of an action ([[ref:sec-annex-d-ssr-pkg-front-25]] has them), and no transition. `{@html}`, class and style attributes, spreads, namespaces, special elements, other events and recursive snippets are the subject of [[ref:sec-annex-d-ssr-pkg-front-23]].
- `hydrate_html` needs that the parser reads the output back (`ReadBack`); the command checks it for each component.

**Command.** `whole-template` takes a component and operations and gives the server output and both traces.

## Whole components with html tags, spreads, namespaces, special elements and recursive snippets (package 00-front-23) {#sec-annex-d-ssr-pkg-front-23}

`SvelteSSR/Pkg00Front23*.lean` add to the components of [[ref:sec-annex-d-ssr-pkg-front-19]] the constructs that need only a translation to the machine. They are cases of `Sx`, `Sx.lower` and `Sx.sem`, so `client_all`, `client_runs`, `client_batch`, `hydrate_runs`, `hydrate_html` and `hydrate_all` are about them.

**Definitions.**

- `AttrX` is a part of a start tag: an attribute, a `class` attribute with arrays and objects, a spread attribute whose object is a literal or one of two objects, a `class:` or a `style:` directive. `cook` translates them to one expression for each attribute. `attrVal` says what the attribute is, without the translation: the objects are merged, and ToClassValue, ToClassAttribute, ClassTokenSet, StyleDeclarations and the rule for boolean attributes give the value.
- `Sx.html` is an `{@html}` tag. It shows the nodes that the HTML parser makes of the value as the content of an element of the namespace of the fragment (`htmlNodes`), so an element that ends SVG or MathML content is an HTML element among the others; the server writes the value between markers.
- `<svelte:head>`, `<svelte:window>`, `<svelte:document>` and `<svelte:body>` are elements of the tree with names that no DOM element has. `liveL` gives the children of the target, and `piecesL` the contents of the `<svelte:head>` elements in `document.head`. Hydration takes the content of a `<svelte:head>` from the head.
- `Event`, `dispatch`: an event of any type, bubbling or not, on an element, the body, the document or the window, and the handlers that it calls, in order.
- `Sx.srec` is a snippet that renders itself. Its meaning has fuel (`AppX.fuel`); where the fuel ends, the content is an instance with the effect `deepStmt`.
- `page` is what the compiler does first: `hoist` moves the special elements before the other nodes of their component, and `place` gives each element and each `{@html}` tag its namespace (InferFragmentNamespace, ElementNamespace, ChildNamespace, SvelteElementNamespace).
- `shown` is a run as the user sees it: the side effects, the children of the target and the contents of the head.

**Theorems.**

- `client_page`, `client_page_quiet`, `page_dom`, `page_unmount` ([[ref:conformance.runtime.client]]): for every component of the language and all operations, the user sees what a run that `RunsW` allows shows; after each flush that ends, the target and the head show the current values; after `unmount` both are empty.
- `hydrate_page` ([[ref:conformance.profile.hydration]]): if the parser reads the body and the head of `render` back, `hydrate` on them succeeds, and every operation shows the user what it shows for the mounted component.
- `cookAt_ok`, `el_dom`: an element has the name and the namespace of the source and, for each attribute that a part of the start tag names, exactly the value that `attrVal` says. `item_ok`, `strip_ok`: ToClassValue of nested arrays and objects.
- `html_dom`, `head_dom`, `global_dom`, `el_handlers`: what the constructs mean.
- `dispatch_el`, `dispatch_still`, `dispatch_window`, `dispatch_outer` (events on the document and the body): the capture handlers run first, from the window to the target, and then the others from the target to the window; an event that does not bubble calls of the others only those of the target that are not delegated.
- `rec_ok`: a recursive snippet means its body, in which it can be rendered again. `fuel_enough`: if the sources of the last flush and the current ones do not reach the end of the fuel (`Shallow`), every larger fuel gives the same meaning. `fuel_runs`: the same for runs, if the fuel suffices for all sources. `client_fuel`, `page_fuel`: if the fuel is enough when each batch starts and after its traversal (`Enough`, which the command checks), the run of the machine is one that `RunsW` allows for the component with any larger fuel, on the client and after hydration; the depth may depend on the state, and effects may write.
- `hoist_perm`, `place_plain`: `page` changes only the order of the special elements and the namespaces.

**Simplifications.** Those of [[ref:sec-annex-d-ssr-pkg-front-19]], so the theorems do not close the two requirements.

- `document.title`, the order of creation of special elements that appear in blocks, handlers in spread attributes, `stopPropagation` and the event object, and the attributes that are properties of form and media elements are the subject of [[ref:sec-annex-d-ssr-pkg-front-25]]. The command refuses a component in which the order of creation could matter (`inOrder`).
- `{@html}` is parsed in a `template`, `svg` or `math` element also when it is the only child.
- The order and the white space of a class String are those of the model; the tests compare the sets of names.
- A snippet can render itself, but two snippets cannot render each other; [[ref:sec-annex-d-ssr-pkg-front-25]] has that.
- The nodes of the model have no identity. That hydration keeps the nodes of the server output is a theorem of [[ref:sec-annex-d-ssr-pkg-front-24]].
- `ReadBack` uses the HTML parser of this library, which does not close elements such as `p` and `li` implicitly.

**Command.** `whole-page` takes a component and operations and gives the two strings of `render` and both traces with the target, the namespaces and the head. For each generated test the machine of [[ref:sec-annex-d-ssr-pkg-front-22]] has to give the same traces.

## The client machine with rounds, versions and eager blocks (package 00-front-22) {#sec-annex-d-ssr-pkg-front-22}

`SvelteSSR/Pkg00Front22*.lean` run the components `AppX` of [[ref:sec-annex-d-ssr-pkg-front-19]], with the constructs of [[ref:sec-annex-d-ssr-pkg-front-23]], on a machine that follows [[ref:sec-processbatch]] and [[ref:sec-markreactions]]. `App.ok` is not needed.

**Definitions.**

- `Sto` has the value, the version and, for a derived, the dependencies of each signal. It also has the [[Reactions]] of all signals as one list of pairs (`ed`); `Sto.sync` gives it after each step the edges of the tree: those that stay keep their order, and new ones are appended ([[ref:sec-commitdependencies]], [[ref:sec-removereaction]]). An array has an identity, which the first signal that stores it gives (`V.named`, `V.same`). The key of a `{#key}` whose expression makes a new array has the newest version of what the expression read (`newest`, `unV`), so each run of the block that a change causes has another key ([[ref:key.change]]). `run` evaluates an expression and brings the deriveds that it reads up to date (`bring`, `chk`: [[ref:sec-updatederived]], [[ref:sec-isdirty]]).
- `Nd` is the effect tree with its nodes; each effect has a status, a status for the next batch, its dependencies and the mark of the traversal and whether it is in EagerBlocks (`Eff`). `markM` is MarkReactions for a phase: outside of a flush, in the traversal, or among the user effects.
- `stp` visits one effect, `round` is a traversal, `rounds` repeats it until nothing is scheduled, `comN` does the commit, `turn` is the turn of a user effect with the eager blocks after it (`eloop`: the list that MarkReactions makes by a walk over [[Reactions]], `Sto.eager`; a block that is skipped when its turn comes is passed over, `nextE`; the ancestors of a block in EagerBlocks run before it, `aims`), `batch` and `flush` put them together. An effect that the next batch has already keeps its mark for it when it runs itself in the current batch (`keepNx`, step 3.b of [[ref:sec-scheduleeffect]]; test `90-formal-pkg-00-front-22/next-batch-mark`).
- `srv` renders on the server and `hyd` claims the nodes. The comments that hydration adopts are beside the tree (`Cms`).
- `Means` is the relation between an expression and its value for the values of the `$state` variables. `seeA S` is a meaning of the constructs (`Alg`): the DOM, the effects and the handlers of each element for the state `S`, and that the shown values are those of the expressions by `Means`.
- `Settled t S n`: the tree `n` has the DOM, the effects and the handlers of `t` for `S`, and each effect has run and has read nothing that has another version now.
- `Acts S as ls S'`: the statements `as` of a function log `ls` and take the `$state` variables from `S` to `S'`, one statement after the other.

**Theorems.**

- `run_ok`, `derived_current`: a derived that is up to date has the value of its expression ([[ref:sec-updatederived]]).
- `client_mount`, `client_settled`, `client_unmount`, `client_all` ([[ref:conformance.runtime.client]]): the DOM after `mount`; in each state that a component reaches, a flush that ends leaves it settled, and a click or a write alone changes nothing in the document; `unmount` then calls the teardown functions in tree order. Effects may write anything.
- `client_event`, `client_click`, `client_write`, `client_hands`: an event of any type on a settled component runs the handlers of the source for it, in the order of `dispatch`, with the logs and assignments of `Acts` ([[ref:sec-event-attributes-client]]); a write from outside changes one variable. So the current values of `client_all` are those that the component has assigned.
- `client_batches`: in each batch the user effects that run are among those collected, in their order, each at most once, and see the DOM for the values that the traversal left.
- `turn_ok`, `dec_iff`, `user_mark`: a user effect runs at its turn if and only if it is dirty then. A write of a user effect gives the others a mark for the next batch, so an effect that nothing else made dirty has no run in this batch ([[ref:reactivity.effect.invalidated-during-user-effects]]). `RunsW` of [[ref:sec-annex-d-ssr-pkg-front-19]] leaves this open. `self_ok`: an effect that is not scheduled again after its run has read nothing that its own writes changed.
- `dom_eager`: the blocks that run between user effects do not change the document ([[ref:sec-runeagerblocks]]).
- `inst_new`: nothing that `mount` creates waits for what it creates later.
- `hyd_ok`, `hydrate_runs`, `hydrate_html`, `hydrate_settled`, `srv_dom`, `server_source` ([[ref:conformance.profile.hydration]]): hydration of the output of `render` with the same props succeeds and gives the signals, the effects, the side effects and, but for comments, the DOM of the mounted component; the server output is the DOM of `mount` for every component, and the HTML text parses to the DOM for the first values if the output has no `{@html}` tag and no special element.

**Simplifications.** The language is the one of [[ref:sec-annex-d-ssr-pkg-front-23]], so the theorems do not close the two requirements.

- `client_all` and `client_batches` are about flushes that end, and do not say in which order effects run. [[ref:sec-annex-d-ssr-pkg-front-24]] states the order for the source text, the error of [[ref:batch.depth-limit]], and that the fuel of a snippet that renders itself is enough. `$effect.pre` functions do not write.
- The commit destroys the branches that eager re-runs have deselected in tree order (`comN`), not in the order of these re-runs ([[ref:sec-processbatch]]). So the teardowns of two blocks that one user effect changes can have another order than in the document. The machine of [[ref:sec-annex-d-ssr-pkg-front-26]] has the order of the commit actions (`comEvs`).
- `hydrate_html` needs that the parser reads the output back (`ReadBack`); the command checks it for each component.

**Command.** `whole-machine` takes a component and operations and gives the server output, both traces, and whether all flushes ended. With `page`, its input and output are those of `whole-page`.

## The order of effects, flushes that throw, and the nodes that hydration keeps (package 00-front-24) {#sec-annex-d-ssr-pkg-front-24}

`SvelteSSR/Pkg00Front24*.lean` prove more about the machine of [[ref:sec-annex-d-ssr-pkg-front-22]], for all of its language.

**Definitions.**

- `Order` is what a construct of the source allows: the side effects (`Lab`: a log, the start of a `$effect.pre` function or of another effect, a teardown function, each with its label in the source) and the user effects collected by its creation, by a traversal of its content, by its destruction and by the commit. `ordA` gives it for each construct, without the machine. Which branches are entered, which blocks run again and which effects are dirty is left open; the order is not.
- `Travs` (the rounds of [[ref:sec-processbatch]]), `Turn` and `Turns` ([[ref:sec-runusereffects]]), `Agains` ([[ref:sec-runeagerblocks]]), `Batch`, `Flushes` and `OpOrd` put these orders together for a batch, a flush and an operation, also without the machine.
- `opRunT` is an operation whose flush can throw `effect_update_depth_exceeded`. A flush that throws makes the dirty effects that have run maybe-dirty (`Nd.quit`, `quit_eff`, step 3.b.ii of [[ref:sec-flushbatch]]); then a flush does nothing until a write schedules an effect (`wakes`).
- `enterN` marks the effects that a traversal visits if it enters only the branches with an effect of a given kind. `openOps`: after a throw, a flush finds a branch in which an effect waits and none that was scheduled since.
- `Fits` and `fitsOps`: no content of the tree is the mark for the end of the fuel, in each batch when its user effects run and after each flush.
- `NN` is a DOM node with a name. `adoptRoot` is `hydrate` on named nodes for an instance with the values of the client, which can differ from those of the server: it claims the nodes, repairs texts and attributes, and keeps `src`, `srcset`, the `href` of a `link` and the content of `{@html}`, with the codes of the warnings ([[ref:sec-hydration-repairs]]). A node that it creates has no name. `mendsN`: the content has nothing that is kept so.

**Theorems.**

- `sync_mem`, `sync_nodup`: the lists of [[Reactions]] have exactly the edges of the effects in the tree and of the deriveds that they use, each once. `eager_mem`, `eager_turn`, `eager_step`: every block that a write of a user effect, or of a block that runs again, marks is in the list that RunEagerBlocks gets.
- `rest_step`: one visit of the machine is the first part of what the rest of the tree waits for (`Rest`). `round_order`, `batch_order`, `flush_order`, `op_order`, `client_order` ([[ref:conformance.runtime.client]], [[ref:effect.order.component]], [[ref:effect.pre.timing]]) and `hydrate_order` ([[ref:conformance.profile.hydration]]): for every component and all operations the side effects have an order that `ordA` and `OpOrd` allow.
- `flush_throws_iff`: a flush throws if and only if batches that ended have used a part of the limit and the rounds of the next one go on through all that is left. `round_enters`: if `openOps` does not hold, a round after a throw enters the branches that [[ref:sec-resolveroots]] marks. `throw_flush`, `throw_rest`, `throw_wake`, `throw_settled`: the next flush does nothing; a write that reaches an effect which is not dirty ends that; from then on each flush that does not throw leaves the component `Settled`. `client_same`, `hydrate_same`: without a throw the runs are those of `client_all` and `hydrate_html`.
- `settled_fuel`, `batch_fuel`, `flush_fuel`: if the fuel is enough on the way, a flush gives the DOM and the effects of the component for every larger bound. `client_page`, `hydrate_page`: the target and `document.head` for the current values, on the client in every state that the component reaches, also after throws, and after hydration for all operations.
- `hydrate_keeps`: if hydration succeeds, all nodes of the target and of the `<svelte:head>` elements are still there, in the same order and the same parents, whatever the target contains. `hydrate_adopts`: it succeeds on the output of `render` for the same component. `hydrate_dom`: with other values on the server the nodes have, but for comments, the DOM of the client, if `mendsN` holds ([[ref:hydrate.text.repair]], [[ref:hydrate.attribute.repair]]).

**Simplifications.** The language is still the one of [[ref:sec-annex-d-ssr-pkg-front-23]], so the theorems do not close the two requirements.

- `ordA` allows every choice that a state could make, so a flush that runs nothing has an allowed order. Which effects run is the subject of `client_batches` and `turn_ok`; no relation has both.
- The order of the blocks that one write invalidates is that of the document. 5.59.2 removes a reaction by a swap with the last one, so after a block has left the reactions of a source the order can be another; the tests avoid this case. This order is implementation-defined ([[ref:sec-annex-e-07-reactivity-list]]).
- The limit of a flush is a parameter of the operation, and the tests throw with a smaller one than the reference has, so they compare no log of a flush that throws. After a throw 5.59.2 leaves the effect that was waiting dirty, and a write that reaches only this effect does not schedule it ([[ref:sec-annex-f-update-depth-waiting]]); the tests write a source of another effect too.
- The state after hydration on a server output with other values is that of the client. An update of a kept attribute or `{@html}` tag after that is not modeled. An empty client value of an `{@html}` tag for which the server rendered nodes is a mismatch ([[ref:html-tag.hydrate.mismatch]] leaves it open), and recovery from a mismatch is not modeled.
- After a throw the next flush that has something scheduled runs all effects that wait. The algorithms and 5.59.2 do not enter a branch in which nothing was scheduled since the throw; Annex E leaves it open ([[ref:reactivity.error.effect-no-boundary-ends-flush]]). `throw_settled` and `client_page` are about this choice. The command says with `open` that it shows, and the generator rejects such a test.
- Text nodes have names, but the tests compare elements only.

**Command.** `whole-machine-24` takes the input of `whole-machine`, and optionally the component with the values of the server (`server`). It gives the server output, the steps on the client and after hydration with the target, the head and whether the step threw, whether the fuel was enough, whether the steps depend on the choice after a throw (`open`), and what hydration leaves: the DOM, for each element its number in the server output, and the warnings.

## Whole components with element properties, bindings, event objects and changing parts (package 00-front-25) {#sec-annex-d-ssr-pkg-front-25}

`SvelteSSR/Pkg00Front25*.lean` add to the components of [[ref:sec-annex-d-ssr-pkg-front-22]] what the user does to form controls and what handlers do to an event. The machine is not changed: `StY` has its state and beside it the inputs of the user, `document.title`, the focus and the calls of `update`. The command `svelte-model whole-dom` runs the definitions below, and `tools/lean-packages/00-front-25.js` generates `90-formal-pkg-00-front-25` from it (32 tests).

**Definitions.**

- `Yx` is the template language; a start tag is a list of parts (`Part`). `Yx.lower` translates a template to `Sx`, and `AppY.lower` a component, with `page`.
- A property (`value`, `checked`, `muted`, `open`, the array of a checkbox group) is an attribute of the machine with a name that starts with a space (`propName`). `propOf` is the property of an element for these values, `cliL` are the nodes on the client, and `srvL` those that the server renders: a property is an attribute, the content of a `textarea` or the selected option.
- `Bind` is a binding as a function binding: a getter and a setter, whose parameter is a field of the event (`Fld`). Its listener is attached to the element and comes before the handlers of the element.
- `Ov` is an input of the user: the property and its value, and the value that the effects had given. It holds as long as the effects give that value (`Ov.holds`). A flush removes it when the effect of the binding has run (`reran`), when a binding of `value` shows the bound value again, and when the value of an attribute is another one (`Ov.keep`).
- `HA` is a statement of a handler: a log, an assignment, `stopPropagation`, `stopImmediatePropagation`, `preventDefault`, `throw`, or `if`; `HA.ex` is its meaning. The machine holds a handler as a list of its statements (`HA.enc`), which `exec` runs.
- `stations` is the way of an event: the capture listeners from the window to the target, the attached listeners outwards, the delegated handlers at the mount target without those of disabled elements around the target of the event, then the listeners of the body, the document and the window. `runSts` calls them with the state `Evt`; `seenParts` puts the errors where the window sees them.
- `globals` orders special elements by the version with which their branch or instance was created, and `StY.headPieces` the contents of `document.head`.
- `opY` is an operation: an event, an input of the user, a write by other code, a flush or `unmount`. `Step'` is what the user sees after it: the side effects, the DOM, the properties of the elements, `document.head`, `document.title` and the focused element.
- `renderY` and `renderHeadY` are the strings of `render`. `hydrateY` compares the nodes of the document with the server view of the template and hydrates the machine.

**Theorems.**

- `client_all_y` ([[ref:conformance.runtime.client]]): in every state that a component reaches (`ReachedY`), a flush that ends leaves the tree settled, and the document and the properties of the elements are the views of the source for the current values, with the inputs of the user that hold. `page_plain`: without inputs they are the views of the source alone.
- `client_event_y`: an event calls the functions of its stations one after the other; an error ends only its function, `stopPropagation` the way after the node, `stopImmediatePropagation` at once (`Way`, `Calls`); the variables have the values that the statements give that ran (`Acts`); the DOM does not change before the next flush. `client_write_y` is about a write by other code.
- `client_event_source` ([[ref:conformance.runtime.client]]): in every state that a component reaches, the functions of the stations of an event are translations of functions of the source, and the signals after the event, and the logs and the error of each call, are those of `saysAll`, which runs the statements of the source by their meaning `HA.ex` and does not mention the machine. `fire_source` is the same for given functions.
- `rows_source`: after a flush that ends, the elements that an event can reach are those that the source means for the current values, in document order, each below its ancestors, with its handlers; `event_rows`: an event does not change them before the next flush.
- `resync_ok` and `flush_bound` ([[ref:bind.value.resync]], [[ref:bind.value.number-same]]): an input of the user that is left after a flush was there before, its element is still there, and it is not one of a control with a text binding of `value`; beside a number binding it is a text of the bound number.
- `client_ends_y`: `mount` shows the source for the first values; after a flush that ends, `unmount` calls the teardown functions of all effects of the source in tree order and leaves nothing in the target and in `document.head`.
- `enc_ok`: the translation of a handler does what `HA.ex` says, for all handlers, scopes and states. `exec_done` and `fire_done`: what an event does to the signals is what one function with the statements that ran does.
- `disabled_skip` ([[ref:event.delegate.disabled]]) and `globals_ok`: the delegated stations of an event, and the order of the listeners of special elements.
- `prop_value` ([[ref:attr.runtime.value-property]], [[ref:bind.value.initial]], [[ref:bind.checked.initial]]): a property has the value of its expression, whatever else is in the start tag. `conv_ok` ([[ref:attr.runtime.property]]), `clsVar_ok` and `spreadVar_ok` are about the other attributes.
- `stamp_holds`, `stamp_gone`, `keep_bound` ([[ref:bind.value.resync]]), `keep_number` ([[ref:bind.value.number-same]]) and `keep_plain` ([[ref:attr.runtime.update]]): when an input of the user stays.
- `hydrate_html_y` and `hydrate_settled_y` ([[ref:conformance.profile.hydration]]): if the parser reads the two strings of `render` back (`ReadBackY`), `hydrate` succeeds, and for all operations each step is that of the mounted component.

**Simplifications.**

- Bindings: a bound value that is undefined when the binding is set up, where the binding assigns what the element has (`bind.value.default-value`, `bind.checked.nullish`, `bind.select.initial-undefined`); `bind:this` is not set to null when its element is destroyed, so the tests use it only for elements that stay; `select` with `multiple`; option, radio and select values that are no Strings are compared as text; `files`, `indeterminate`, `focused`, `innerHTML`, `textContent`, `innerText`, the dimension bindings, the media bindings other than `muted`, and those of `svelte:window` and `svelte:document`; form reset; the rules for a focused control (`bind.value.focused-deferred`).
- Attributes: `selected` on an option, `defaultValue`, `defaultChecked`; `value` and `checked` in a spread attribute; an `autofocus` that changes. The `selected` and `muted` attributes that the server renders stay after hydration; the model leaves them out and the tests remove them.
- Titles: a `<title>` is one expression in the component; there is no document title before the component. Creation order: branches and instances are ordered by WriteVersion at their creation, and two that are created without a new version between them keep document order.
- Handlers: other members of the event, `return`, an event that is not cancelable, one that another handler dispatches, and errors in effects. The dispatch reads the elements as they were at its start.
- `{@html}` as the only child of a table is parsed with its `tbody` on the client; hydration of it and of markup that ends foreign content is not covered (`ReadBackY` is false; the second is implementation-defined).
- More than two snippets that render each other. An attachment expression is covered if it gives the same function for the same value; one that creates a function on each evaluation runs again also if the value was set and set back before the flush.
- The meaning of `Yx` is that of its translation (`Sx.sem` of `Yx.lower`); there are theorems for its parts, but none that gives `Yx` a meaning without the translation and compares the two.
- The nodes of the server output are compared as a whole with those of the template, not claimed one by one with their properties (`hydrateY`).
- The tests leave out what Annex F describes as defects: inputs of the user in an element without a binding before the first update after hydration ([[ref:sec-annex-f-hydrated-value-reapplied]]), an `ontoggle` handler that reads the variable of `bind:open` ([[ref:sec-annex-f-attach-order]]), items of an `{#each}` that have only a `<svelte:head>` ([[ref:sec-annex-f-head-each]]), and content of a block that starts with a render tag whose snippet changes after hydration ([[ref:sec-annex-f-render-tag-hydrate-start]]).

## Whole components with await blocks, exceptions and error boundaries (package 00-front-26) {#sec-annex-d-ssr-pkg-front-26}

`SvelteSSR/Pkg00Front26*.lean` extend the language of [[ref:sec-annex-d-ssr-pkg-front-23]] and the scheduler of [[ref:sec-annex-d-ssr-pkg-front-22]] by `{#await}`, expressions that throw and `<svelte:boundary>` with `onerror`, `failed`, `reset` and `pending`.

**Definitions.**

- `Yx` and `AppY` are the language. `throw` is an expression, and a promise is a value (`Val.prom`). `AppY.lower` translates a component to `AppX`: an expression becomes its value (`vl`) and what it throws (`er`); a guard, a `$effect.pre`, logs what a block or the texts and attributes of a fragment throw (that of a `{#key}` has another label, since the server does not evaluate the expression, [[ref:key.server.no-evaluation]]); an `{#await}` and a boundary become an `{#if}` on a hidden `$state` variable, with a mark that says where their variables are.
- `W` is the machine: the signals and the tree of package 00-front-22 with a batch flag, the tasks of the runtime, the microtasks, the last run of each `{#await}` and how each promise was settled. `visitsE`, `roundsE`, `turnE`, `eagerE`, `batchE` and `flushE` are the traversal and the flush with exceptions, on the same `stp` and `markM`, with the same lists of [[Reactions]] and order of eager blocks (`W.at`, `nextB`). An `{#await}` that a user effect marks is one of the blocks of RunEagerBlocks ([[ref:sec-runeagerblocks]]; `W.woken`), and the commit tears branches down in the order in which their blocks recorded their commit actions (`comEvs`, [[ref:sec-processbatch]]). `flushSync`, `microE` and `settled` are `flushSync()`, the microtasks and the callback of a promise.
- `switch` changes the branch of an `{#await}` or a boundary at once ([[ref:sec-updatebranchslot]]). `nearest` and `raise` are [[ref:sec-invokeerrorboundary]]; `scan` applies it to the side effects of new content, and `outward` gives the order of the teardowns ([[ref:sec-createboundary]]). `task` has [[ref:sec-boundaryfail]], and `reset` the reset function.
- `Halt` is the outcome of an operation that does not end: an exception that no boundary handles, or the bound of a flush.
- `mountE`, `hydrateE` and `renderE` are `mount`, `hydrate` and `render`. `evE` evaluates an expression as JavaScript does, with exceptions.

**Theorems.**

- `throws_ok`: the two expressions of the translation say what `evE` gives: the exception that is thrown first, or the value.
- `op_okE`, `mountE_ok`: every operation keeps the signals consistent and the tree good (`Inv`), also one that ends with an exception. `runE_live`: a change always has a batch.
- `client_finished`, `client_dom` ([[ref:conformance.runtime.client]]): in every state that a component reaches by events, writes, flushes, settled promises and microtasks, a `flushSync()` that returns without an exception leaves no task and no batch, and the DOM, the effects and the handlers are those for the current values. `client_unmountE`: `unmount` then calls the teardown functions in tree order.
- `await_shown`, `boundary_shown`: what an `{#await}` and a boundary contribute to this DOM for each value of their state.
- `inst_gets`, `stp_new`, `visit_keeps`: new content and a visit write only `$state` variables of the instances that they create, at places where the tree has none. So no visit changes the state of an `{#await}` or the mode of a boundary; only the steps of the machine that the document names do (`hear`, `arrive`, `takes`, `reveal`, `reset`, `task`).
- `await_stale`, `await_gone`: the callback of a promise that a later run replaced, or whose block is destroyed, does nothing.
- `nearest_some`, `nearest_none`, `raise_uncaught`: the innermost boundary around the exception that has `onerror` or `failed` takes it (and nothing from its own `pending` snippet), and the exception leaves the operation if and only if there is none. `scan_ok`: the same for exceptions while content is created, after which no exception is left among the side effects.
- `batch_sees`: the user effects of a batch run when the document is finished for the values that the traversal left, up to and including the first that throws.
- `event_source`, `write_source`: the logs and assignments of an event are those of the statements of the source, if they call no `reset()`; a write changes one variable.
- `hydrate_mount`, `render_source` ([[ref:conformance.profile.hydration]]): hydration of the output of `render` succeeds and gives the state and the side effects of `mountE true`, so the theorems above hold after it; `render` throws the first exception in the order of the document, or its HTML is the DOM for the first values.

**Simplifications.** The theorems do not close the two requirements.

- `client_finished` takes the state of an `{#await}` and the mode of a boundary as current values. That they are those of the last promise and of the last exception or `reset()` is in the definitions (`arrive`, `task`, `reset`), and the generated tests compare it; there is no theorem for whole runs.
- Content that throws is created to its end, with `undefined` for the expression, and then removed. The side effects after the exception are dropped, so a program cannot see it.
- The command refuses components in which the boundary around the code that reads a derived, constant, prop or parameter that throws is not around its declaration ([[ref:svelte-boundary.catch.update-outside-derived]]), handlers that throw, and effects or `onerror` functions that call `reset()`. Teardowns do not throw. [[ref:sec-annex-d-ssr-pkg-front-27]] and [[ref:sec-annex-d-ssr-pkg-front-29]] have them.
- The server evaluates the texts and attributes of a fragment in the order of the document, the client after its blocks. So `renderE` looks for the exception in a second translation (`Cx.srv`) that has a guard just before each text and element. No theorem says that this translation throws exactly if the one for hydration does.
- An exception of a prop, an argument of a snippet or a constant is thrown where the value is read. The reference evaluates them on the server when the component, the snippet or the fragment is rendered, so there it can throw another exception, or one of a value that is never read. For arguments and constants Annex E leaves this open. The generated tests have no such exception.
- Effects, blocks and boundaries are found by their place in the tree; `W.born` tells a boundary from an earlier one at the same place.
- The warning `derived_inert` is not modelled.
- There is no `transformError`, so an exception leaves `render`, and no server output has a `failed` snippet.
- After an exception that no boundary handles the machine stops; no theorem and no test is about the document then. No test has an exception that leaves a microtask.
- The order of tasks and side effects is that of the machine; the theorems of [[ref:sec-annex-d-ssr-pkg-front-24]] about it are not about this machine. A flush that reaches its bound ends the operation (`Halt`); the error of [[ref:batch.depth-limit]] is not modelled. If a change of an `{#await}` or a boundary marks blocks in the turn of a user effect, they run after those that the effect marked, in tree order.

**Command.** `whole-errors` takes a component and operations and gives the server output or its exception, and both traces with the exception that left an operation.

**Generated tests.** `tools/lean-packages/00-front-26.js` writes `90-formal-pkg-00-front-26`: chosen and random components, on the server, after `mount` and after hydration. They have no effect that has a teardown and throws when it runs again ([[ref:sec-annex-f-teardown-repeated]]), and the random ones have no `{#await}` in content that a task can create: `svelte@5.59.2` can then lose the effects of this content ([[ref:sec-annex-f-await-nested-effects]]). No random component has a `pending` snippet that throws ([[ref:sec-annex-f-boundary-hydrated-pending-throws]]).

## One language and one machine for whole components (package 00-front-27) {#sec-annex-d-ssr-pkg-front-27}

Packages [[ref:sec-annex-d-ssr-pkg-front-19]] to [[ref:sec-annex-d-ssr-pkg-front-26]] have three languages for whole components: templates with all kinds of nodes, components with bindings and the event object, and components with `{#await}`, exceptions and boundaries. This package joins them. A component of `SvelteSSR/Pkg00Front27Lang.lean` can use all of their constructs together, and one machine with one set of theorems runs it.

**Definitions** (`SvelteSSR/Pkg00Front27Lang.lean`, `SvelteSSR/Pkg00Front27.lean`).

- `Yz`, `AppZ`: the language. `of25` and `of26` embed the languages of [[ref:sec-annex-d-ssr-pkg-front-25]] and [[ref:sec-annex-d-ssr-pkg-front-26]]. `Yz.toE` translates the parts of a start tag, titles, render tags with a choice and pairs of snippets into the language of package 00-front-26, whose translation (`AppZ.prog`) adds the guards for exceptions.
- `StZ`: the machine `W` of package 00-front-26 (signals, tree, batches, tasks, microtasks, promises) with the document of package 00-front-25 around it: what the user gave to the elements, `document.title`, the focus and the calls of `update`. `OpZ`: events, inputs of the user, writes, `flushSync()`, promises that settle, microtasks and `unmount`.
- `execZ`, `runHsZ`, `runStsZ`, `fireZ`: a dispatch. The functions of an element and then those of the next one run on the machine; an exception ends a function and is reported to the window, in a microtask if other handlers of the same delegated dispatch have thrown before, and does not go to a boundary. `reset()` of a boundary acts at once, in the middle of the function.
- `resyncF`: which inputs of the user stay after an operation. `W.asks`, `W.give`: the focus of an element with `autofocus` ([[ref:sec-annex-d-ssr-pkg-front-32]]). An element that is disabled or hidden gets no focus.
- `saysAllZ`, `exZ`: what the handlers of the source text do, statement by statement, without the translation.
- `renderZ`, `runHydrateZ`, `ReadBackZ`: the two strings of `render` or its exception, and `hydrate` on the nodes that a parser makes of them.

For this package the machine of package 00-front-26 follows the document in three more points. An `{#await}` that a user effect marks is a block of RunEagerBlocks ([[ref:sec-runeagerblocks]]): it runs before the next user effect, and its clause enters the document at the commit (`W.woken`, `eagerE`). The commit ([[ref:sec-processbatch]]) tears branches down in the order in which the blocks recorded their commit actions (`W.cq`, `comEvs`). An attachment with a value that changes is no block, and changes in the traversal of the next batch (`managed`, `aside`).

**Theorems.** Each holds for all components of the language and all sequences of operations (`ReachedZ`).

- `client_all_z` ([[ref:conformance.runtime.client]]): after a `flushSync()` that returns, no task and no batch is left and the variables of each blocks have the values of their items; the DOM without comments, the properties of the form controls, the effects, and the elements with their handlers are those of the source for the current values, and no effect waits for a run. `client_mount_z`: the same for the DOM directly after `mount`, if nothing that is created throws or waits for a promise.
- `client_event_z`: an event calls the functions in the order of the dispatch. Each does what its statements say, up to its first exception; the exception reaches no boundary, and is reported once. `client_event_source_z`, `low_enc_ok`, `value_ok`: the same in terms of the source text: conditions, `throw`, the methods and fields of the event, and expressions with JavaScript's order of evaluation.
- `client_write_z`: a write from outside changes one variable and starts a batch. `client_unmount_z`: `unmount` runs the teardowns of the effects of the source, in their order, and leaves an empty document.
- `client_batches_z`, `batch_order_z`: a flush is a sequence of batches. The user effects of a batch run in the order in which the traversals collected them, each at most once, and those before the first one that disturbs the document see the DOM of the source for the values at the commit.
- `hydrate_mount_z`, `hydrate_html_z`, `hydrate_settled_z`, `render_source_z` ([[ref:conformance.profile.hydration]]): if a parser reads the output of `render` back, `hydrate` succeeds, all later steps are those of the same program started without a document (`AppZ.mount true`), and `client_all_z` holds for them. In that program `{#await}` blocks and boundaries start with their pending clause, as in the server output, so these theorems do not compare with `mount`; `render` throws the first exception, or its strings are the document of the source for the first values.
- `sem_hy`, `hydrate_means_mount_z`, `hydrate_agrees_z` (`SvelteSSR/Pkg00Front27Same.lean`): hydration and `mount`. What the source means for given values does not depend on how the component started, so after a flush the hydrated component shows what the mounted program means. If a hydrated component and a mounted one, each after its own operations and a flush, give the expressions that the source evaluates the same values (`agree`), they have the same nodes, the same effects in the same order and the same elements with their handlers. `sem_hom` is the lemma behind it: a map between two meanings of the constructs carries over to whole components.

`SvelteSSR/Pkg00Front27Examples.lean` shows that the hypotheses can hold, and that the machine has the order of eager re-runs and of the commit.

**Simplifications.** The theorems do not close the two requirements.

- The hydration theorems need that the parser reads the output of `render` back (`ReadBackZ`); the command checks it for each component. [[ref:sec-annex-d-ssr-pkg-front-28]] has a condition on the source for the components of [[ref:sec-annex-d-ssr-pkg-front-25]], and [[ref:sec-annex-d-ssr-pkg-front-31]] for this language.
- That the same operations after `hydrate` and after `mount` lead to the same values, the hypothesis `agree` of `hydrate_agrees_z`, is not proved. The command computes it after each flush and the generator requires it for every test; without a pending clause the generator requires equal runs.
- What the source means is the meaning of its translation (`AppZ.prog`). Only the handlers have a meaning of their own (`exZ`).
- The labels of the source are below 536870910 (`smallYL`), since the translation uses the numbers above.
- The state after an exception that leaves the runtime is that of the machine where it stopped. The tests compare the exception and the log.
- [[ref:sec-annex-d-ssr-pkg-front-29]] and [[ref:sec-annex-d-ssr-pkg-front-32]] extend the machine, and the second one lists what it still simplifies.
- The other simplifications of package 00-front-26 stay: no `transformError`, the order of tasks and of the side effects of a traversal is only in the definitions, and `client_all_z` takes the state of an `{#await}` and of a boundary as current values.

**The constructs of the grammar.** This table says for each construct of [[ref:sec-annex-a]] and of the runes whether the language has it, or which operation the machine still needs. It is the plan for the next steps.

| construct | in the language, or what is needed |
| --- | --- |
| text, comment, `{e}`, `{@html e}` | covered; the nodes of `{@html}` are those of the HTML parser with all its rules for tokens, implied end tags and foreign content; `noscript` as without scripting |
| elements, omitted end tags, void elements, namespaces | covered (omitted end tags are the subject of `SvelteSyntax`), with attachments and actions that change on void elements; that the output is read back is a condition on the source (`AppZ.reads`) |
| attributes: text, expression, shorthand, mixed, `class` with arrays and objects, `style`, `{...o}` | covered for objects that are literals or are selected from a table; objects as values are in [[ref:sec-annex-d-lean-pkg-00-front-30]]; needs: these values in the machine |
| `class:`, `style:` | covered |
| `bind:value`, `checked`, `group`, `open`, `muted`, `bind:this`, function bindings | covered; `bind:this` gives a name for the element; needs: elements as values |
| other bindings: media, dimensions, `files`, `innerHTML`, `textContent`, `indeterminate`, of `svelte:window` and `svelte:document` | needs: an operation in which the host changes a property and sends the event, as `OpZ.user` does for the form controls |
| event attributes, delegated or not, capture, with a condition, in a spread attribute | covered |
| `use:` | covered without a destroy function that throws and without arguments that throw |
| `{@attach}` | covered for functions of the script, a choice of two, and one function for each value |
| `transition:`, `in:`, `out:`, `animate:` | needs: a state between shown and destroyed for a branch, an operation for time, and the events of the transition in the order of the commit |
| `{#if}`, `{:else if}`, `{:else}`, `{#key}` | covered |
| `{#each}` | covered with and without keys, for arrays of numbers whose key is the item; `{:else}` can be written as an `{#if}` around it; arrays, patterns and keys as values are in [[ref:sec-annex-d-lean-pkg-00-front-30]]; needs: these values in the machine, an index variable, and the error for duplicate keys |
| `{#await}` with `{:then}`, `{:catch}` | covered for one variable, also hydrated over another clause of the server; that a component behaves after `hydrate` as after `mount` is a theorem unless the block is created during hydration with a thenable; needs: the patterns of [[ref:sec-annex-d-lean-pkg-00-front-30]] in the machine |
| `{#snippet}`, `{@render}` | covered: parameters, recursion, two mutually recursive snippets, a choice of two; snippets as values and optional calls have their meaning in [[ref:sec-annex-d-lean-pkg-00-front-36]]; needs: these in the machine (props, `children`, exports) |
| `{@const}` | covered for one variable; needs: the patterns of [[ref:sec-annex-d-lean-pkg-00-front-30]] in the machine |
| declaration tags, `{@debug}` | needs: `$state` in a fragment, which is the script of a component without props; `{@debug}` is an effect that logs |
| components | covered for a fixed component with props and `bind:`; components as values have their meaning in [[ref:sec-annex-d-lean-pkg-00-front-36]]; needs: these in the machine, spread and rest props, `children`, defaults that are evaluated lazily, event and `$$props` of legacy mode |
| `svelte:head`, `title`, `svelte:window`, `svelte:document`, `svelte:body` | covered |
| `svelte:element` | covered, also with `null` and with a namespace |
| `svelte:boundary` | covered: `onerror`, `failed`, `pending`, and `reset()` in handlers, effects of attachments and `onerror`, also hydrated on any target, where it behaves as after `mount` if no `pending` snippet is hydrated; needs: attributes that are functions of the script, and for `transformError` a boundary whose first mode is given |
| `svelte:options` | runes mode only; needs: `customElement` output |
| `svelte:component`, `svelte:self`, `svelte:fragment`, slots, `on:`, `let:` | needs: legacy mode, below |
| `<style>` | covered: `AppZ.scoped` gives the elements that the analysis marks the scope class, for a component whose own style sheet is given; needs: the class name as the hash of the style sheet |
| `$state` with values and with `raw` | covered for primitive values and arrays that are replaced; the other values are in [[ref:sec-annex-d-lean-pkg-00-front-30]]; needs: these values in the machine |
| `$state` proxies, `$state.snapshot`, `$state.eager`, class fields | evaluated by [[ref:sec-annex-d-lean-pkg-00-front-30]] on the store of the signals, with the subclasses and accessors of [[ref:sec-annex-d-lean-pkg-00-front-33]]; needs: this evaluation in the machine, and the effect of `$state.eager` |
| `$derived`, `$derived.by`, assignments to a derived | expressions are covered; functions with statements are in [[ref:sec-annex-d-lean-pkg-00-front-30]]; assignments to a derived are in [[ref:sec-annex-d-lean-pkg-00-front-33]]; needs: both in the machine |
| `$effect` | covered: logs, assignments, conditions, exceptions, nested effects, and a teardown function with the same statements |
| `$effect.pre` | covered with the same statements; what comes after it in its component is created after its first run ([[ref:effect.pre.init]]); needs: the same for the siblings of the component |
| nested effects, `$effect.root`, `$effect.tracking`, `$effect.pending` | nested effects and `$effect.tracking` are covered; `$effect.root` needs: roots outside of the tree of the component; `$effect.pending` needs: async |
| `$props`, `$bindable`, `$props.id` | covered for names and `bind:`; needs: defaults, rest props, ids |
| `$inspect`, `$inspect.trace`, `$host` | needs: effects of development mode; the host element of a custom element |
| stores (`$name`, `svelte/store`) | needs: a source that a subscription in an effect writes, and synchronous callbacks |
| context (`setContext`, `getContext`, `createContext`) | needs: a map for each instance, which `inst` hands to the instances below; no operation of the scheduler |
| `onMount`, `onDestroy`, `untrack`, `flushSync`, `tick`, `settled` | the first three, and `flushSync()` from outside and in handlers, are covered; needs: `flushSync()` inside an effect, which is a flush inside of a flush |
| async: `await` in the script, the template and deriveds, `fork`, `hydratable` | needs: several batches at once, each with its own values of the sources, and blockers for the effects |
| legacy mode: `let`, `$:`, `beforeUpdate`, `afterUpdate`, `$on` | the values and the equality of signals ([[ref:sec-safeequals]]) are in [[ref:sec-annex-d-lean-pkg-00-front-33]]; needs: the pre-effects of `$:` with writes, invalidation by identity, and the slots of [[ref:sec-annex-d-legacy-model]] |

**Values as a parameter.** [[ref:sec-annex-d-lean-pkg-00-front-30]] has the structure of the values (`Vals`), an instance with all kinds of values, and the proof that `Val` and `pv` are another one. It removes the three obstacles: a signal has a number, not a closed expression; an exception is a separate result of an evaluation; and the store counts the identities of objects. The machine still runs with `Val` and `pv`. The section lists the declarations that have to change, and has the store and the records of effects for any values. The edges and the schedule of the machine for any values are in [[ref:sec-annex-d-lean-pkg-00-front-35]].

**Command.** `whole-joined` takes a component and operations. It gives the server output or its exception, and the traces after `mount` and after hydration, with the exception that left an operation, and for each flush whether the hydrated and the mounted component have the same values (`agree`).

**Generated tests.** `tools/lean-packages/00-front-27.js` writes `90-formal-pkg-00-front-27`: 17 chosen components, each of which mixes constructs of several packages, and 24 random ones, on the server, after `mount` and after hydration. A longer search (`FUZZ`, `SEED`) compared about 2700 more random components with `svelte@5.59.2`. Their differences led to the corrections of the machine, to the simplifications above, which the generator now avoids, and to one defect of the reference: head content of a boundary stays in the document when its hydration throws ([[ref:sec-annex-f-boundary-hydrate-head]]). The last 540 had no difference, and neither had 300 more in which the generator also required `agree`.

## Whole components: the parser of the server output, recovery and repairs (package 00-front-28) {#sec-annex-d-ssr-pkg-front-28}

`SvelteSSR/Pkg00Front28*.lean` remove the check of each output from the hydration theorems of [[ref:sec-annex-d-ssr-pkg-front-25]]: a condition on the source of a component says that the HTML parser reads the two strings of `render` back. They also have what `hydrate` does with other nodes than those of the server output. The machine is not changed. The command `svelte-model read-back` runs the definitions below, and `tools/lean-packages/00-front-28.js` generates `90-formal-pkg-00-front-28` from it (28 tests).

**Definitions.**

- `parseIn` is the HTML parser for a fragment in a context element, `parseBody` in the target and `parseHead` in `document.head`: the tokenizer of the HTML standard, and the tree construction with implied end tags, the scopes, the list of active formatting elements and the adoption agency algorithm, foster parenting, the insertion modes of tables and `select`, the form element pointer, and foreign content. The insertion mode is a function of the open elements, and in a `template` element of its mode (`modeT`, `modeOf`).
- `okStart` says for the open elements that a start tag opens its element where it stands; `okText` that a character is text there. `okL` checks nodes, `onlyOK` the content of an element with text only, and `htmlOK` the string of an `{@html}` tag: it gives the same nodes in the page as on the client.
- `Exp.abs` computes the values that an expression can have on the server: a list of values, any value without U+0000 (`clean`), or any value. A prop has the values of its expression, a derived too, an item those of the collection, and a `$state` variable those of its initial expression.
- `goodT` decides with them that everything that the server can render for a template node is read back; `App.reads` is the condition for a component with its props. `App.bare` says that a component has no element property and no title.
- `runRead` parses the two strings, hydrates and runs the operations. `hydrateAny` and `runAny` give the instance for any nodes, and its steps.
- `repair` extends the claims of [[ref:sec-annex-d-ssr-pkg-front-24]]: the content of an `{#if}` with another branch than on the server is replaced ([[ref:if.hydrate.mismatch]]), and an `{#each}` adopts the first items, creates those that are missing and removes those that are too many ([[ref:each.hydrate.count]]). `repairRoot` is what a hydration that succeeds leaves; `none` is a mismatch. `hydrateDoc` is [[ref:sec-hydrate]] with `recover` not false on the nodes of any target: without a start marker the hydration fails without a warning, and with a mismatch with `hydration_mismatch`; then the target is emptied and has the content of the mounted component.
- `Slot` is a value that hydration kept ([[ref:attr.runtime.hydration-src]], [[ref:hydrate.html.kept]]): what is shown, and the last value of the client. `holdL` puts the slots into a document.
- `accepts` is the condition of the compiler for an element in its ancestors ([[ref:html.placement.parent]], [[ref:html.placement.ancestor]]), with the tables of the library `SvelteStatic`.

**Theorems.**

- `start_ok`, `finish_ok`, `feed_text`, `okL_reads`: in every state of the parser with the open elements for which the conditions hold, a start tag opens exactly its element, the end tag closes it, and a text is one Text node; so nodes that satisfy `okL` are read back.
- `run_abs`: the machine computes only values that `Exp.abs` allows.
- `srv_fine`, `read_body`, `read_head` ([[ref:conformance.profile.hydration]]): for every component with `App.reads`, the parser makes of the two strings of `render` the nodes that hydration expects. `read_render` is the same for the strings of [[ref:sec-annex-d-ssr-pkg-front-22]], if the component also satisfies `App.bare`.
- `hydrate_reads`: `hydrate` on these strings succeeds, and for all operations, inputs of the user included, each step has the side effects, the document, the properties, the title and the focus of the mounted component.
- `server_adopted`, `render_adopted` ([[ref:api.hydrate.adopt]], [[ref:api.hydrate.surrounding]]): on the server output of the component for the same props, also between other nodes, `hydrateDoc` succeeds, gives no `hydration_mismatch`, and all nodes of the target are still there, in the same order and the same parents.
- `mismatch_iff` ([[ref:hydrate.mismatch.warning]]): `hydration_mismatch` is given exactly if the target has a start marker and the difference is not one that is repaired. `repair_mild`: a repair gives no other warnings than those of the values that stay. `no_marker` ([[ref:api.hydrate.no-output]]): without a start marker the target is emptied without a warning. `trailing_mismatch` ([[ref:hydrate.mismatch.trailing]]): an element or a comment between the content of the root instance and its end marker is a mismatch.
- `hydrate_doc` ([[ref:api.hydrate.mismatch-recover]], [[ref:conformance.runtime.client]]): whatever the target contains, it shows the content of the client afterwards, for the components of `repaired`; after a failure it has nothing else and none of its nodes of before.
- `recover_ok`: the instance after `hydrate` runs as the mounted one. For the server output this is `adopted_runs`; for other nodes `hydrateAny` takes the mounted instance by definition.
- `repaired`: whatever values, branches and numbers of items the server rendered, if there is no mismatch the content between the nodes around the server output is the DOM of the client, for components without `{@html}`, `src`, `srcset` and `href` of a `link`; the nodes of the server that are still there are in the same order and the same parents. `if_repaired`: an `{#if}` whose markers name the other branch never causes a mismatch if the blocks in its server content are closed. `each_repaired` ([[ref:each.hydrate.count]]): an `{#each}` with more or fewer items neither, if the items that both have can be hydrated: these keep their nodes, the others are created or removed. `repair_adopt`: where the blocks are those of the server, the repairs change nothing.
- `slot_shows` ([[ref:hydrate.html.update]]): the value of the server is shown while the client value is that of the hydration, and after the first change always the client value. `hold_sameL`: slots without a difference do not change the document.
- `accepted_starts`: in the content of ordinary elements, an HTML element that the compiler accepts opens where it stands, but for the names of `gaps`. `accepted_rows`: the same for the children of `table`, `thead`, `tbody`, `tfoot`, `tr` and `colgroup`, but for `style`, `script` and `template`. `rejected_child`: what the compiler rejects because of the parent does not open there, but for the parents `rt`, `rp`, `optgroup`, `head`, `html` and `frameset`, and outside of `select`.

The names of `gaps` are accepted by the table of [[ref:sec-content-model-table]] at places where the parser does something else: `center`, `details`, `dialog`, `dir`, `figcaption`, `figure`, `search`, `summary`, `listing` and `xmp` close a `p` element; `li`, `dd`, `dt`, `nobr` and the ruby elements have rules that look further than the table; the others are not read back anywhere (`plaintext`, `image`), need another rule (`option`, `optgroup`, `svg`, `math`), or are left out (`template`, `noscript`). On the other hand the table has no scopes and no namespaces, so it rejects for example a `p` in a `button` in a `p`, which the parser reads back. Whether the compiler is to reject the names of `gaps` is an open question ([[ref:sec-annex-f-unclear]]). `Pkg00Front28Examples.lean` has examples for both.

**Simplifications.** The theorems do not close the requirement. They are about the components of [[ref:sec-annex-d-ssr-pkg-front-25]]; [[ref:sec-annex-d-ssr-pkg-front-31]] has the condition for the language of [[ref:sec-annex-d-ssr-pkg-front-27]], and has extended the parser and the abstract values.

- The parser reads `noscript` as without scripting and ignores `frameset`. In `select` it has the rules of parse5.
- An attachment or an action of a void element is a child of it in the translation, so such a component is refused.
- `hydrateAny` does not run the hydration on nodes other than the server output, and no theorem links it to `hydrateDoc`. Both do not give the side effects of the attempt that is given up, the removal of its listeners, or what it leaves in `document.head`; `recover: false` and exceptions during hydration are left out; the scripts of the tests of the recovery log nothing.
- `repair` is about the document directly after hydration; that later updates act on these nodes is only tested. An `{#await}` in another state is not repaired.
- Which elements the slots of a document belong to is computed by the command for elements that no block moves.
- The tests leave out which option of a `select` without a value is selected when a block inserts or removes options, and `svelte:element` in MathML ([[ref:sec-annex-f-element-mathml]]).

**Command.** `read-back` takes a component and operations, and optionally the component with the values of the server, other HTML for the target, HTML after the content of the root instance or around the server output, and the places whose server value stays. It gives `App.reads`, the parsed output, both traces, and what `hydrateDoc` leaves, with the warnings.

**Generated tests.** Chosen components: lists, terms and ruby elements, the parts of a table, SVG and MathML with `class` and `style`, titles and `textarea`, `select`, `{@html}`, `svelte:element`; another branch, other items, values that stay; recovery from foreign HTML and from trailing nodes; a server output between other nodes. 14 random components, of which every third one is hydrated over the output for other values.

## Whole components: effects with statements, owners of deriveds, and the order of eager blocks (package 00-front-29) {#sec-annex-d-ssr-pkg-front-29}

This package extends the machine of [[ref:sec-annex-d-ssr-pkg-front-27]] and proves the theorems of that section again for the larger language. The changes are in the modules of packages 00-front-26 and 00-front-27; `SvelteSSR/Pkg00Front29*.lean` has new theorems about the machine.

**What the machine does now** (`SvelteSSR/Pkg00Front26.lean`, `SvelteSSR/Pkg00Front27Lang.lean`, `SvelteSSR/Pkg00Front27.lean`).

- `Fx`, `StmtZ.prog`: a `$effect` or `$effect.pre` whose function, and whose teardown function, is a list of logs, assignments, exceptions, conditions, `$effect.tracking()` and nested effects. In the tree it is an instance without nodes: a cell for each statement, which is 1 if the last run has evaluated it; an effect that reads what these statements have read (`readL`); a block for each nested effect; and a mark with the statements, which `execP` runs.
- `runPrg`: RunEffect ([[ref:sec-runeffect]]). The nested effects are destroyed in the order of their creation, the teardown function runs, then the function. An effect that was destroyed while it ran keeps nothing, and the teardown function that it returned runs at once.
- `W.view`, `W.saw`, `W.assign`: what a teardown function reads ([[ref:sec-teardown-view]]): the values from before the writes of the batch, and the current value of a variable that a teardown function has written, until another function writes it.
- `visitsE`, `roundsE`: a write of a `$effect.pre` or a teardown function during the traversal does not repeat the traversal; the effects that had been visited run in the next batch ([[ref:reactivity.effect.invalidated-during-traversal]]). An effect that invalidates itself, a write of the runtime and an effect that is scheduled in the batch do repeat it.
- `W.owned`, `catches`, `raise`, `refuse`: an exception of a derived goes to the boundary around the owner of the derived, and the reader goes on with `undefined` ([[ref:svelte-boundary.catch.update-outside-derived]]), in templates, effects and handlers (`hold`).
- `W.orphan`: if the owner of the derived is destroyed, nothing takes the exception and the reader goes on (step 1 of [[ref:sec-invokeerrorboundary]]): a function reads the derived again after its exception has removed the content that the function belongs to.
- `reset1`: `reset()` in the function of an attachment, and in `onerror`, where it is an error ([[ref:svelte-boundary.reset-onerror]]).
- `latch`: the function of a conditional handler next to a spread attribute is chosen when the attributes are updated.
- `renew`: a `{#key}` with an array literal has a new array each time that its expression is evaluated.
- `syncH`: `flushSync()` as a statement of a handler. It is the log with the label `syncL` in the syntax of the packages before.
- `resetH`: in the dispatch of an event a reset function does something once. A second call only warns, also if a `flushSync()` between them has shown the `failed` snippet of a new exception ([[ref:svelte-boundary.reset-noop]], [[ref:svelte-boundary.reset-again]]).
- `userZ`, `Mt.tick`: after an `input` event a binding of `value` waits for a tick, which flushes everything ([[ref:bind.value.resync]]). So the tasks of `{#await}` blocks that are queued by then run together.

**Theorems.** All theorems of [[ref:sec-annex-d-ssr-pkg-front-27]] hold for this language. `client_event_source_z` includes `flushSync()`. `client_batches_z` names two documents of a commit, before and after the teardown functions of the branches that leave; the first one is that of the source for the values that the traversal left, if no function has written a variable during the last traversal (`wrote`). `client_unmount_z` has the teardown functions with their statements. New are:

- `eager_order` ([[ref:sec-runeagerblocks]], [[ref:sec-updatebranchslot]]): for every state, `eagerE` is a run `EagerZ` of RunEagerBlocks, which ends only when no block waits, an exception leaves it or the steps of the model are used up, that re-runs some blocks `ks` in this order, and the list of commit actions afterwards is `order` of the list before and `ks`. `order_first`: a block that had no action is behind exactly those that had one or have re-run before it. `order_nodup`: no block is there twice. `absorb_cq`, `rounds_cq`: the traversal and what follows from side effects record none.
- `Moves`, `absorb_mv` to `flushSync_mv`: what the functions of the machine can do to its promises, callbacks, runs of `{#await}` blocks and commit actions.
- `promises_z` ([[ref:conformance.runtime.client]], [[ref:conformance.profile.hydration]], [[ref:sec-createawaitblock]]): for every component, mounted or as the program that hydration runs, and all operations, if no exception has left it: a promise has the first outcome that the operations gave it; a callback that waits is one of a promise that no operation has settled; a callback that is queued for the last run of a block is one of the promise of this run; a run that is over is not one of a promise that is not settled.
- `waits_z`, `waits_settled` ([[ref:conformance.runtime.client]], [[ref:sec-createawaitblock]]): for the same components and operations, a run of an `{#await}` that is not over is one of a promise and still has its callback: it waits, or it is queued if the promise is settled, unless a microtask called it when the block was destroyed (`Lost`). `promises_z` alone would hold for a machine that registers no callback.
- `track_deps`, `reads_close`, `depsOn_off` ([[ref:sec-commitdependencies]]): the effect in the tree depends on the cells and on what the expressions of the statements whose cell is set read, in their order.
- `run_deps`, `exec_done`, `sites_close` ([[ref:sec-updatereaction]], [[ref:sec-commitdependencies]]): the link to the run. At the end of a run of `execP` each statement that it has evaluated is one of the function, and the effect depends on all that its expression reads. Every other dependency is a cell, or comes from a statement whose cell was set before the end of the run.

`SvelteSSR/Pkg00Front29Examples.lean` shows that the hypotheses can hold.

**Simplifications.** The two requirements stay open. The other simplifications of [[ref:sec-annex-d-ssr-pkg-front-27]] stay, but for those that its text no longer has.

- [[ref:sec-annex-d-ssr-pkg-front-32]] has removed five simplifications that were listed here: the first run of a `$effect.pre`, `autofocus`, the first `update` of an action, the listeners of the window, the document and the body during a dispatch, and exceptions of a `<title>`.
- `flushSync()` in an effect and `$effect.root` are not in the language.
- If an exception leaves a `flushSync()` in a handler, the effects that it prevented wait for the next flush. The document drops the batch, and they run only when they are scheduled again ([[ref:sec-flushbatch]]). A generated test ends there.
- The visits of a traversal have the order of the nodes, not that of the effect tree, in which the template effect of a fragment comes after its blocks, and the effect of a spread attribute is one of its own. This shows only in which of two exceptions comes first and in what an exception that leaves the flush has changed before.
- An exception that passes several deriveds before it reaches a handler or an effect gives `undefined` for the whole expression. In the reference only the inner derived is `undefined`, or the outer one keeps its old value because its owner is destroyed.
- `heldBy` does not ask where the handler is. Exceptions in the arguments of `use:` and of an attachment with a key are left out.
- The generator avoids two defects of the reference with effects that write what they read or whose teardown functions run twice ([[ref:sec-annex-f-self-invalidation-dropped]] and the entries next to it), and deriveds that can throw in tables of classes and spread attributes, whose items JavaScript evaluates all.
- Two runs of a component make different arrays for a `{#key}` with an array literal, so `agree` is false for them; the generator accepts this only for such components.

**Generated tests.** `tools/lean-packages/00-front-29.js` writes `90-formal-pkg-00-front-29`: chosen components for the points above and 24 random ones, on the server, after `mount` and after hydration, with a log, the DOM, the properties, the focus and the exceptions after each step. A longer search (`FUZZ`, `SEED`) of about 1700 more random components found, besides errors of the model that are corrected (`W.orphan`, `resetH`), only differences of the kinds above and one defect of the reference: if the content of a boundary throws while it is hydrated, after a component inside an element, hydration fails and the component is mounted anew ([[ref:sec-annex-f-boundary-hydrate-nested-component]]). The document is then right, but the script of the component runs twice. The focus is not compared any more once the element that has it is disabled or hidden, because the host takes the focus from it at a time of its own.

## Whole components: the server side of the joined language, and hydration of any target (package 00-front-31) {#sec-annex-d-ssr-pkg-front-31}

`SvelteSSR/Pkg00Front31*.lean` bring the condition on the source of [[ref:sec-annex-d-ssr-pkg-front-28]] to the language of [[ref:sec-annex-d-ssr-pkg-front-27]], and run `hydrate` on any target instead of defining what it leaves. The parser and the abstract values of package 00-front-28 were extended in their own modules. The machine is not changed: the statements about the joined language use its translation and the nodes of its server output only. The commands `svelte-model read-joined` and `hydrate-run` run the definitions below, and `tools/lean-packages/00-front-31.js` generates `90-formal-pkg-00-front-31` from them.

**The parser** (`Pkg00Front28Parse.lean`, `Pkg00Front31Refs.lean`). `parseIn` now has the tokenizer of the HTML standard with all named and numeric character references, DOCTYPE, CDATA sections, `plaintext`, the script data escape states and the unusual ends of comments, and in the tree construction the insertion modes of `template`, elements that the rules take from the middle of the open elements (the end tag of a `form`, an `a` element around an integration point), and the other rules that package 00-front-28 left out. It was compared with parse5 8.1.1 on random strings; the differences that are left are deviations of parse5 from the standard (a CDATA section in a `desc`, `foreignObject` or `title` element, several U+0000 in a row in foreign content, and the end tag `tfoot` in a row without a table) and the one named under the simplifications.

**Definitions.**

- `htmlNodes`, the nodes that the client creates for an `{@html}` tag, are those of `parseIn` with a `template`, `svg` or `math` element as context ([[ref:sec-renderhtmltag]]). `htmlFine` also asks that a tag that is the only content of an element gives the same nodes with this element as context ([[ref:html-tag.only-child]]).
- `Poss` has the values that each signal can have on the server, so `Exp.abs` gives a `$state` variable the values of its initial expression. `sameTokens` compares the tokens of the whole tokenizer, so a string with character references, a DOCTYPE or a bogus comment is accepted.
- `AppZ.out` puts the effect of an attachment or an action with a value that changes before a void element instead of into it, where no element can have content.
- `AppZ.reads` is the condition of package 00-front-28 for the translation of a component of the joined language with its props, `BackZ` the check of the output itself, which holds for more components. `runReadZ` parses the two strings of `render`, hydrates and runs the operations.
- `hydR` is HydrateRoot ([[ref:sec-hydrateroot]]) as a run: scripts run, expressions are evaluated and nodes are claimed in one pass, with the local repairs of texts, attributes, `{#if}` and `{#each}`. If it stops, `Lost` has the side effects up to there, the teardown functions of the effects that had run, and the warnings of the elements that were claimed. `hydrateRun` is `hydrate` with the option `recover` ([[ref:sec-hydrate]]).
- `App.steady` is a condition on the source without its props: no `{@html}`, only constant element names, no `svelte:head` in a branch or an item, and no text next to another one across a `svelte:head`.

**Theorems.**

- `reads_back`, `render_reads_z`: for every component with `AppZ.reads`, the parser makes of the two strings of `render` the nodes that hydration expects, and these are, without comments, those that the source means for the first values.
- `hydrate_reads_z` ([[ref:conformance.profile.hydration]]): `hydrate` on these strings succeeds, and for all operations, also events with inputs of the user, promises that settle and `reset()`, each step is that of the hydrated program. This is `hydrate_html_z` of package 00-front-27 without the hypothesis `ReadBackZ`. `reads_settled_z`: after any operations and a `flushSync()` that returns, the document is that of the source for the current values. `reads_agree_z`: a hydrated and a mounted component whose expressions have the same values have the same nodes, effects and handlers.
- `void_toE`: `AppZ.out` gives the same nodes in the same order; `out_same`: it changes nothing else.
- `hydR_ok`: the run claims what `repair` claims for the tree that `mount` creates; if it stops, its side effects and its teardown functions are the first ones of `mount` and of `unmount`.
- `run_hydrate` ([[ref:api.hydrate.interactive]], [[ref:api.hydrate.mismatch-recover]], [[ref:api.hydrate.no-output]]): whatever the target and `document.head` contain, `hydrateRun` ends with the instance and the side effects of `mount`; before these come those of the attempt that was given up, and none if it succeeds. `run_refused` ([[ref:api.hydrate.mismatch-no-recover]], [[ref:api.hydrate.no-output-no-recover]]): with `recover: false` it throws `hydration_failed` exactly where the other call mounts. `run_trailing` ([[ref:hydrate.mismatch.trailing]], [[ref:hydrate.mismatch.warning]], [[ref:attr.runtime.hydration-src-warning]]): if only the end marker does not follow, the attempt did all that `mount` does, and the warnings `hydration_attribute_changed` of all its elements come before `hydration_mismatch`. `run_reads`: on the output for the same props nothing is given up. `run_any`: `runAny` of package 00-front-28, which took the mounted instance by definition, is what the run gives.
- `other_server`, `run_other` ([[ref:hydrate.text.repair]], [[ref:hydrate.attribute.repair]], [[ref:if.hydrate.mismatch]], [[ref:each.hydrate.mismatch]]): if the source satisfies `App.steady`, `hydrate` on the output that `render` gives for any other props, and any other initial values in the script, succeeds without a mismatch, also with `recover: false`. `other_trailing` ([[ref:api.hydrate.mismatch-recover]], [[ref:api.hydrate.mismatch-no-recover]]): with an element or a comment before the end marker of this output the hypotheses of `run_trailing` hold, for the same props and for others.

`Pkg00Front31Examples.lean` has components for the hypotheses, and shows that `run_other` needs the condition: an `{@html}` string that becomes empty, and a `svelte:head` in a branch that only the server chose, are a mismatch.

**Simplifications.** The theorems do not close the requirements.

- `run_*` and `other_server` are about the language of [[ref:sec-annex-d-ssr-pkg-front-25]], without `{#await}`, exceptions and boundaries.
- `AppZ.reads` refuses an `{@html}` string in which the parser implies end tags or moves nodes, such as `<ul><li>1<li>2</ul>`; for a component with its props `BackZ` can be checked instead. The abstract values add `undefined` to those of a `$state` variable and take each part of an expression alone, so an `{@html}` tag whose string is put together from an open tag in one variable and an end tag in the source is refused. A `svelte:element` that can be a void element and has an attachment that changes is refused.
- The server output has no attributes `onload` and `onerror` that record events of load/error elements with `use:` ([[ref:sec-event-replay]]); package 12-events-07 has them for one element.
- `transformError`, with the `failed` snippet in the server output, and the scope class of `<style>` are not in the translation. The index variable and patterns of `{#each}` are not in the language.
- The contents of a `template` element are its children in the model, and `noscript` is parsed as without scripting. A fragment whose context is a part of a table, with a `template` in a `select`, is parsed in the mode "in select in table" where the standard has "in select".
- When the content attribute `value` of an `input` element is removed after hydration is not modelled; the tests compare it after a flush.
- A string of an `{@html}` tag that contains an empty comment hydrates in the model; the reference takes the comment for the end of the tag and reports a mismatch ([[ref:sec-annex-f-html-hydrate-empty-comment]]).
- A `hydrateRun` that succeeds gives the document that `hydrate` leaves (`left`) and the instance of `mount` (`st`), not an instance whose nodes are those of this document. So its steps do not show the `src` that hydration keeps ([[ref:attr.runtime.hydration-src]]); package 00-front-28 has that for single attributes (`Slot`).
- If an attempt stops within the content, the model has the warnings about the attributes of the elements before that place. 5.59.2 checks the attributes of a fragment when all of it is created, so it gives fewer; which ones is implementation-defined ([[ref:sec-hydration-mismatch]]). The tests compare them only for nodes after the content.

**Commands.** `read-joined` takes a component of the joined language and operations, and gives both traces, the parsed output, `reads`, and whether `BackZ` holds. `hydrate-run` takes a component of package 00-front-25 and operations, and optionally the component with the values of the server, other HTML, HTML before the end marker, edits of the target, and `recover`. It gives `steady`, what the attempt did, the warnings, the error, the document with the elements that are kept, and the steps after it.

**Generated tests.** Chosen components: attachments and actions on elements without content; `{@html}`, element names and `textarea` contents that depend on state, in blocks and boundaries; strings for the rules of the parser, once for all three modes and once for the client; `hydrate` on the server output, with trailing nodes, on other HTML and on an empty target, with and without `recover`; the order of the warnings of an attempt that is given up, in development mode; and over the output for other props. 8 random components of the joined language and 3 random components that are each hydrated with four sets of props over the output for one of them.

## Whole components: the first run of `$effect.pre`, exceptions during a creation, and the focus (package 00-front-32) {#sec-annex-d-ssr-pkg-front-32}

This package corrects the machine of [[ref:sec-annex-d-ssr-pkg-front-27]] and [[ref:sec-annex-d-ssr-pkg-front-29]] in five points in which it did not follow the document. The changes are in the modules of packages 00-front-22 to 00-front-29, whose theorems all hold for the changed machine. `SvelteSSR/Pkg00Front32.lean` has the new theorems. The language and the commands stay as they are.

**What changed.**

- `Yx.prog` with a rest, `prgRest`, `frontE`: what a component has after a `$effect.pre` with statements - the statements behind it and the template - is in a block that a cell of the effect selects. The cell is empty when the component is created, so nothing of this part exists before the function has run.
- `W.create`: after the first run of the function the cell is set, and the part is created with the values that the function has written ([[ref:effect.pre.init]], [[ref:sec-instantiatecomponent]]). It gets the version of the branch around the component (`reborn`), so that its listeners and its head content stand before those of what follows. In the program of a hydration the part is there from the start, for the nodes of the server; it is made again, and its effects from before do not run (`W.early`). The mark of the effect says whether there is such a part (`Prg.staged`); without one the program does not ask whether it is hydrated.
- `W.contentStops`, `W.newStops`, `outward`, `fall`, `close`: an exception during a creation destroys the effects that are being created from the inside out ([[ref:sec-createeffect]]), first those within the branch or the component in which it was thrown. If no boundary takes it, all that is new is destroyed (`W.base`), and an effect whose function has not run has no teardown function (`W.ahead`).
- `W.asks`, `W.give`, `Task.focus`: a new element with a truthy `autofocus` queues a task, which gives it the focus if it is in the document, can have it, and no element of the document has it ([[ref:attr.runtime.autofocus]]).
- `W.shows`: the task that replaces a pending snippet found by hydration runs before those for the focus of what comes after the boundary, in the order of the creation.
- `liveFns`, `runGsZ`: when an event reaches the window, the document or the body, it calls the listeners that are there then, and not one that a function before it has removed.
- `seenEvs` with `startLabel`: a change of the parameter of an action calls `update` only after the action was called ([[ref:use.update]]).
- `Yz.title`: the expression of a `<title>` has no guard in the creation; an effect evaluates it, and its exception is one of this effect ([[ref:svelte-head.title.client]]).
- `Sto.syncFast` with the theorem `sync_fast` (`@[csimp]`): the lists of [[Reactions]] are computed with a hash table. The definition in the theorems is the old one.

**Theorems** ([[ref:conformance.runtime.client]]).

- `rest_waits`: for the program that the translation makes of any part behind a `$effect.pre`, at every place and in every state, if the variable of the first run is `undefined`, the creation has no side effect, writes nothing and gives no node. `create_once`: when the variable is set, a later run of the function creates nothing of this part. `rest_shown`: what the source shows of this part is nothing before the first run and all of it afterwards; with `client_all_z` this is the document after each flush.
- `outward_once`, `outward_inside`: the teardown functions that an exception runs are those of all destroyed effects, each once, and for every `d` those of the effects within at least `d` of the scopes that the exception leaves come before the others.
- `give_focus`: the task moves the focus exactly if no element of the document has it and the element can have it. `give_first`: of several elements the first one that can have the focus keeps it, whatever tasks follow. `asks_waits`: the creation itself does not move the focus.
- `title_later`: on the client the translation of a `<title>` has no expression that can throw in the creation; on the server its text has the guard. `title_run`: if the exception ends the function of the effect, the function has set no title; otherwise it sets the title to the text of its value. `title_unset`: if no boundary around the element is able to handle errors, the run of the effect ends with the exception, which leaves the flush, and `document.title` is unchanged ([[ref:svelte-head.title.client]]). These two are in `SvelteSSR/Pkg00Front32Title.lean`.
- `client_event_source_z` (`SvelteSSR/Pkg00Front27Hand.lean`) now says for the window, the document and the body that in every state of the machine their listeners are functions of the source (`live_from`), and that the dispatch calls those of the state in which the event arrives.

`SvelteSSR/Pkg00Front32Examples.lean` shows that the hypotheses can hold and runs a component for each point.

**Simplifications.** The two requirements stay open. The simplifications of [[ref:sec-annex-d-ssr-pkg-front-29]] stay, but for those that its text no longer has.

- The part that waits for a `$effect.pre` is that of its own component. What a parent has after the component is created before the function runs; it shows the new value after the next flush.
- If a `$effect.pre` changes what the server has rendered, hydration repairs this content. The hydration of this package does not; that of [[ref:sec-annex-d-ssr-pkg-front-37]] does.
- RunEagerBlocks runs an `{#await}` that a user effect has marked before the other blocks.
- A write by the teardown function of a nested effect during the traversal is in the document that an attachment of the same flush sees; in the reference it is there after the next batch.
- `Exp.cat` gives the empty String for `undefined`, also where JavaScript evaluates a template literal with other text.
- That the function of a `$effect.pre` has run once before `W.create` creates the part behind it, and that `update` is not called before the action, are in the definitions and the tests; no theorem states them.
- When an error boundary handles the exception of the expression of a title, the model does not set `document.title`. The document allows this, and that the title is set with the empty String for the expression ([[ref:svelte-head.title.client]], Annex E). The generated test does not compare the title after such an exception.

**Generated tests.** `tools/lean-packages/00-front-32.js` writes `90-formal-pkg-00-front-32`: 10 chosen components for the points above and 24 random ones, on the server, after `mount` and after hydration, compared as in [[ref:sec-annex-d-ssr-pkg-front-29]]. The driver compares the whole log of each step; the case in which a shorter log was accepted is gone. A longer search (`FUZZ`, `SEED`) compared 1500 more random components with the changed machine, on the server, after `mount` and after hydration. It found eight differences: four are hydrations after a `$effect.pre` that changes what the server has rendered, two are cases of which of two exceptions of one creation comes first (the order of template effects, [[ref:sec-annex-d-ssr-pkg-front-29]]), one is an exception of a derived that only the condition of an attachment reads, which the server does not evaluate and the machine does, and one was an error of the order of tasks after hydration, which is corrected (`W.shows`). After this correction 200 further random components gave no difference.

## Whole components: hydration is mount (package 00-front-34) {#sec-annex-d-ssr-pkg-front-34}

The modules `SvelteSSR.Pkg00Front34*` compare a hydrated component of the joined language ([[ref:sec-annex-d-ssr-pkg-front-27]]) with the mounted one ([[ref:conformance.profile.hydration]]). The earlier theorems compare it with a program that starts with its pending clauses, or need that the expressions have the same values in both (`agree`).

**Definitions.**

- `hydrateH`, `beginH`: `hydrate` on the nodes of the server output. The flag of hydration is on while the content is claimed and what follows from its side effects is done, and is then switched off without a write ([[ref:sec-hydrateroot]]). `Pkg00Front26.begin` writes the variable of the model that holds the flag; this gives all later signals other versions than after `mount`, although no document can show it.
- `runH`: `hydrateH` on what the HTML parser of [[ref:sec-annex-d-ssr-pkg-front-28]] makes of two strings, then the operations.
- `AppZ.free`: the source has no `{#await}` and no boundary with a `pending` snippet. `AppZ.calm`: the source may have them, but the creation of the component for its props reaches no boundary with a `pending` snippet and no `{#await}` with a thenable, throws nothing, and runs no effect with statements at once. An `{#await}` whose value is no thenable may be reached (`seeE`, `hush`). `AppZ.alike` is one of the two.
- `W.off`, `Rel`: two machines that are equal but for the value of the flag, with a tree that does not name it.

**Theorems.**

- `hydrate_is_mount`: if the parser reads the output of `render` back (`BackZ`) and `AppZ.alike` holds, `hydrate` succeeds, and for all operations the states and the traces are those of `mount`: side effects in order, from the script on, nodes, properties, head, title, focus and exceptions ([[ref:conformance.profile.hydration]]).
- `hydrate_is_mount_source`: the same with conditions on the source only, `AppZ.reads` and `AppZ.free`.
- `hydrated_mount`: the machine after `hydrate` equals the machine after `mount`. `hydrated_eq`: `hydrate` succeeds for every component of the language.
- `inst_off`, `inst_see`, `stp_off`: the creation of content, and a visit of an effect, do not depend on the flag, if the template does not name it, or if no expression that is evaluated names it.
- `absorb_rel`: neither does what follows from side effects: exceptions, boundaries, nested effects. `absorb_still`: the same if the tree names the flag, but the side effects are only logs and the first runs of `{#await}` blocks with values that are no thenables.

**Where the two differ.** A component that creates an `{#await}` with a thenable, or a boundary with a `pending` snippet, while it is hydrated has another start by [[ref:await.hydrate.pending]] and [[ref:svelte-boundary.hydrate.pending]]: the pending content is in the document at once, and its effects run, while `mount` shows the clause at the next `flushSync()` or in a microtask, and never creates the snippet of a boundary whose content waits for nothing. `Pkg00Front34Examples.lean` has one component for each, for which the conclusion of the theorem is false. This is the exception that [[ref:conformance.profile.hydration]] itself makes for these requirements. For all other components no difference is allowed.

**Simplifications.** The theorems do not close the requirement.

- `AppZ.alike` refuses some components for which no difference is allowed: an exception, or an effect with statements that runs at once, while a component is created whose source has an `{#await}` or a `pending` snippet, but which reaches no thenable and no such snippet. The generated tests compare each of the two runs of such a component with the reference, and do not decide whether a difference between them is one of those above.
- The theorems compare what a document shows and logs. That `hydrate` keeps the nodes of the target ([[ref:api.hydrate.interactive]]) is not in them, and the generated tests do not check it.
- `beginH` shows the content of boundaries later only if the component is not `free`; a component that is `free` has no boundary with a `pending` snippet.
- The target has the nodes of the server output for the same props. Other targets are in [[ref:sec-annex-d-ssr-pkg-front-31]], for a smaller language.
- The language is that of [[ref:sec-annex-d-ssr-pkg-front-27]], with its table of what is missing.

**Command.** `hydrate-joined` takes a component and operations and gives the traces after `mount` and after `hydrate` (`runH`), the server output, and whether `reads`, `same` (`BackZ`), `free` and `alike` hold.

**Generated tests.** `tools/lean-packages/00-front-34.js` writes `90-formal-pkg-00-front-34`: a component with exceptions, writes of effects and bindings that creates `{#await}` and `pending` content only after hydration, one that hydrates such content, one that hydrates `{#await}` blocks with values that are no thenables and later gives them promises, and 6 random ones. If `alike` holds, a test has one trace for `mount` and `hydrate`. A longer search (`FUZZ`, `SEED`) compared 1200 more random components with `svelte@5.59.2` and found no difference between `mount` and `hydrate` that the model does not have, and three between the machine and the reference: two where a `reset()` in a handler adds or removes a listener of the body or the window, and one in which element with `autofocus` gets the focus. [[ref:sec-annex-d-ssr-pkg-front-32]] corrects both. A second search with other seeds compared 150 components and found no difference. Both searches used the machine from before [[ref:sec-annex-d-ssr-pkg-front-32]]. With the present one 200 further components gave no difference.

## Whole components: hydration on any target (package 00-front-37) {#sec-annex-d-ssr-pkg-front-37}

The modules `SvelteSSR.Pkg00Front37*` run [[ref:sec-hydrate]] for the joined language ([[ref:sec-annex-d-ssr-pkg-front-27]]) on whatever nodes the target and `document.head` have ([[ref:conformance.profile.hydration]]), and add the scope class of `<style>` to the language ([[ref:css.scope.mark]], [[ref:css.scope.mark-stable]]).

**Definitions.**

- `hydrateZ`, `runAnyZ`: `hydrate` on any target, then operations. The machine of the attempt runs the program of `mount` with the flag of hydration on. The nodes are claimed and repaired for its tree by `repairRoot` of [[ref:sec-annex-d-ssr-pkg-front-28]], so content that a boundary has removed, or that a `$effect.pre` has changed, is content that differs from that of the server. The result has the side effects of an attempt that is given up (`tryZ`), with its teardown functions.
- `cuts`, `instC`, `attempt`: the places whose content is not claimed because the server had another branch, fewer items or another clause; what is created there is created as by `mount`.
- `clearN`, `headsOf`, `emptyL`: a title has no node to claim, and the text of a `textarea` in the target is not looked at.
- `AppZ.scoped`: the component with a style sheet. `nodesL` is the template that PruneStyleSheet sees ([[ref:sec-css-analysis-template]]), computed from the source; `scopeL` puts a `class:` directive with the scope class on the elements that it marks, before the other directives. The result is a component of the same language, so every theorem about `mount`, `render` and `hydrate` holds for it.

**Theorems.**

- `any_is_mount`: if `AppZ.alike` holds ([[ref:sec-annex-d-ssr-pkg-front-34]]), the states and steps after `hydrate` are those after `mount`, for every target and all operations; an attempt that succeeds has logged nothing else ([[ref:api.hydrate.interactive]], [[ref:api.hydrate.mismatch-recover]]).
- `any_server`: on the output of the server for any other props and first values, `hydrate` gives nothing up, also with `recover: false`, if the source without its titles is `steady` and the attempt throws nothing that no boundary takes. Other branches, items, `{#await}` clauses and states of boundaries are repaired, also where a `$effect.pre` has changed what the server rendered.
- `any_render`: `render` for some values, the HTML parser, `hydrate` with other values, and all operations, with conditions on the two sources only.
- `any_total`: `hydrate` always gives an instance: that of the attempt with the claimed nodes, or that of `mount` in the emptied target. `any_doc`: the document after it. `any_refused`: `recover: false` throws `hydration_failed` where the other call mounts, and changes nothing otherwise.
- `any_head`, `head_after` ([[ref:if.hydrate.mismatch]], [[ref:each.hydrate.mismatch]], [[ref:await.hydrate.mismatch]], [[ref:svelte-head.hydrate]]): after a hydration that succeeds or that is given up, `document.head` has the head content that the machine shows, each once, without the titles, whatever the server rendered there. This is about `headAfter`, which removes what no `svelte:head` of the client has claimed, and nothing else (`unclaimed_last`). `svelte@5.59.2` keeps it ([[ref:sec-annex-f-mismatch-hydrate-head]]).
- `attempt_fits`: the tree of every attempt represents its template, and no block of it waits for a commit (`begin_idle`, `instC_ok`, `pends_instC`).
- `scope_items`: exactly the marked elements get the scope class, and no other start tag changes ([[ref:css.scope.mark]]); `scope_frame`: nor does any other node, expression, special element or child component; `scoped_app` states both for a component with its style sheet. `scoped_class`: the `class` attribute is then ToClassAttribute of the value, the scope class and the directives; `scoped_other`: no other attribute changes.
- `hydrate_is_mount` and `hydrate_is_mount_source` ([[ref:sec-annex-d-ssr-pkg-front-34]]) now cover components that are created behind a `$effect.pre` with statements: the cell for this content asks whether the flag is `true`, which only the program of the server has, so hydration creates the content after the first run of the function, as `mount` does.

**Simplifications.** The theorems do not close the requirement.

- Content that is not claimed behind a `$effect.pre` is created by the function of the effect, which does not know `cuts`: its `{#await}` blocks and boundaries show their pending content at once (`rough`). The generated tests leave such a run out.
- What an attempt has logged is not known if it is given up behind a `$effect.pre`, or behind content that `instC` has created. The side effects then have to end with those of `mount`, and what comes before them is not compared.
- Which structural differences in the middle of the content are detected is implementation-defined. The model gives up at the first node that does not match; a random test in which the reference does not notice a removed or added element is not compared.
- There is no `transformError`, and `any_server` has the conditions of `App.steady` ([[ref:sec-annex-d-ssr-pkg-front-31]]).
- The order of the claims in `document.head` is that of the elements of the client. Head content of a branch that only the server had can be claimed by a later `svelte:head`; the hydration is then given up if the nodes do not match. `any_server` has no component with a `svelte:head` in a branch or an item (`App.steady`).
- `any_is_mount` is about the machine. That the nodes which hydration kept are those that later steps change is not a theorem; `any_doc` relates the nodes of the target to the machine only at the end of `hydrate`, and only if no element has a value that hydration keeps (`mendsN`).
- `scoped` is applied to one component; the name of the class is an argument, not the hash of the style sheet.

**Command.** `hydrate-any` takes a component, operations, and optionally the component with the values of the server, other HTML, nodes before the end marker, changes of the target, `recover` and a style sheet, and gives the traces after `mount` and after `hydrate`, what the attempt has logged, its warnings, the elements that are kept, and which conditions of the theorems hold.

**Generated tests.** `tools/lean-packages/00-front-37.js` writes `90-formal-pkg-00-front-37`: five chosen components (every kind of target, content behind a `$effect.pre`, exceptions, pending content, and a style sheet) and ten random ones, each mounted and hydrated several times. The generator stops if a result contradicts `any_is_mount` or `any_server`. A longer search (`FUZZ`, `SEED`) compared 1125 more random components with `svelte@5.59.2`; it found no further difference, but left out 1067 of 5625 runs (sources that are not `steady` over the output for other values, `rough`, or a defect in Annex F). Earlier searches compared 1000 others; what they found is corrected in the model, or is named above, in Annex E or in Annex F, except for two differences of the machine after `mount`: the teardown function of a `$effect.pre` does not run if a boundary without `failed` hands the exception of a derived on to the boundary around it, and the teardown function of an attachment runs if a derived that it reads throws and its boundary destroys it.
