---
id: sec-annex-d-ssr
title: Lean model of server rendering and hydration
---

The library `SvelteSSR` of the Lean project in `formal/lean` ([[ref:sec-annex-d-core]]) models server rendering and hydration ([[ref:sec-ssr-hydration]]) for a subset of templates: text runs with expression tags, regular elements with static, expression, concatenated, boolean and event attributes, and `#if`, `#each` and `#key` blocks. It defines:

- the HTML serialization of a DOM, with the escaping of text and attribute values, void elements, raw text elements and comments;
- a model of the HTML parser, precise enough to state what "parsing the server output as HTML" yields ([[ref:text.server.escape]], [[ref:ssr.output.markers]]);
- the server output of a template, with hydration markers, and the DOM that the client mounts, both computed from one evaluation of the template;
- hydration: claiming the server-rendered nodes, repairing texts, attributes and blocks, and recovering from a hydration mismatch.

It proves that parsing the serialization of a DOM gives back that DOM, that the escaping of texts and attribute values is safe, that parsing the server output gives the client DOM up to comments and empty texts, that hydrating the server output gives the client DOM, with its event listeners, by adopting the server-rendered nodes, and that the repairs of texts, attributes and blocks do what [[ref:sec-hydration-repairs]] requires. An executable, `svelte-model ssr` and `svelte-model hydrate`, runs the model, and a generator produces conformance tests from it. Like the rest of this annex, this clause is informative and adds no requirement.

## Files {#sec-annex-d-ssr-files}

| File | Content |
|---|---|
| `SvelteSSR/Basic.lean` | the DOM `DNode`, listeners, the name tables (void, raw text, boolean attributes, the attribute names of the subset, admitted elements), `normList`, `stripList` ([[ref:sec-annex-d-ssr-dom]]) |
| `SvelteSSR/Serialize.lean` | escaping and HTML serialization `serList` ([[ref:sec-annex-d-ssr-serialize]]) |
| `SvelteSSR/Parse.lean` | the tokenizer `run`, the tree construction `feed` and `parseHtml` ([[ref:sec-annex-d-ssr-parse]]) |
| `SvelteSSR/RoundTrip.lean` | serializable DOMs `wfList` and the round trip `parse_serialize`, escaping safety |
| `SvelteSSR/Template.lean` | the template subset `T`, the oracle `SsrOracle`, evaluation, the server and client trees, admissible templates ([[ref:sec-annex-d-ssr-render]]) |
| `SvelteSSR/Hydrate.lean` | claiming, repairs and `hydrate` ([[ref:sec-annex-d-ssr-hydrate]]) |
| `SvelteSSR/Theorems.lean` | `ssr_of_mount`, `ssr_parse`, `hydrate_ssr`, the repair theorems and their lemmas ([[ref:sec-annex-d-ssr-theorems]]) |
| `SvelteSSR/Exe.lean` | the table oracle and the subcommands `ssr` and `hydrate` ([[ref:sec-annex-d-ssr-executable]]) |
| `SvelteSSR/Examples.lean` | `#guard` checks of the model on small templates |
| `SvelteSSR/Axioms.lean` | the axiom audit: a `#guard_msgs` for each theorem |
| `tools/gen-lean-ssr-tests.js` | the test generator ([[ref:sec-annex-d-ssr-tests]]) |
| `tests/suite/90-formal-ssr/` | the generated tests |

Every definition cites, in its documentation comment, the clause ids and requirement ids it models. Helpers that model no requirement of their own (the states of the HTML tokenizer, the JSON conversions of the executable, the predicates used by the proofs) cite the clause of this annex they belong to, and the tokenizer and parser states also link to the HTML standard. `SvelteSSR` adds nothing to `SvelteCore`; it uses its abstract syntax (`SvelteCore.Node`) and JavaScript fragments (`SvelteCore.Js`) and does not use `SvelteRender`.

## DOM {#sec-annex-d-ssr-dom}

A `DNode L` is a text node with its data, a comment with its data, or an element with a name, its attributes (a list of name and value), its listeners (of type `L`) and its children. Strings are lists of code points. On the client `L` is `Listener V`: the event type, whether the listener is a capture listener, and the handler value. A DOM parsed from HTML has no listeners.

`normList` removes the comments, the empty text nodes and the listeners: it is what remains of a DOM when the hydration markers are removed ([[ref:ssr.output.markers]]), and what an HTML serialization can express, since an empty text node has none. `stripList` removes the comments only: it is the DOM of a hydrated instance without its hydration markers ([[ref:sec-hydration-markers]]).

## Serialization {#sec-annex-d-ssr-serialize}

`serList` writes a list of nodes as HTML text:

- a text node as its data with `&` replaced by `&amp;`, `<` by `&lt;` ([[ref:text.server.escape]]) and U+000D by `&#13;`;
- a comment as `<!--`, its data and `-->`;
- an element as its start tag, its content and its end tag. Each attribute is written as a space, the name, `="`, the value with `&`, `"` and `<` replaced by `&amp;`, `&quot;` and `&lt;` (EscapeAttribute of [[ref:sec-serializeattribute]]) and U+000D by `&#13;`, and `"`. A void element has no content and no end tag ([[ref:markup.element.server]]); the content of a raw text element (`script`, `style`) is written verbatim ([[ref:markup.element.server-raw]]); a `pre` element whose content starts with a line feed gets one more line feed after its start tag, since the parser drops the first one ([[ref:markup.whitespace.pre-newline]]).

The escaping of U+000D and the extra line feed of `pre` go beyond what [[ref:sec-serializeattribute]] and [[ref:text.server.escape]] spell out; [[ref:sec-annex-d-ssr-findings]] explains why they are needed.

## Parsing {#sec-annex-d-ssr-parse}

`parseHtml` is a model of the HTML parser of the HTML standard ([HTML, parsing](https://html.spec.whatwg.org/multipage/parsing.html)), applied to a `body` as the children of an element in the "in body" insertion mode:

1. input preprocessing: U+000D U+000A and a lone U+000D become U+000A;
2. a tokenizer that reads one code point at a time, with the states of the HTML tokenizer for data, tag open, end tag open, tag name, the attribute states (double-quoted, single-quoted and unquoted values, with duplicate attributes dropped), self-closing start tags, markup declarations, comments, bogus comments, character references, and the RAWTEXT content of `script` and `style`;
3. a tree construction with a stack of open elements: a start tag of a void element inserts an element (the void element names of [[ref:sec-void-elements]] other than `command`, which the HTML parser treats as an ordinary element), another start tag pushes one, an end tag closes up to the open element of that name if there is one and is ignored otherwise, characters are appended to the last text node, U+0000 is ignored, and a line feed right after a `pre` start tag is ignored; at the end, the open elements are closed.

The limits of the model are:

- only the character references `&amp;`, `&lt;`, `&gt;`, `&quot;` and `&#13;` are decoded; any other `&` is a literal `&`;
- the comment less-than sign states, the script data escape states, DOCTYPE, CDATA and processing instructions are not modelled, and a RAWTEXT end tag is recognized only when `>` follows the name directly;
- the tree construction is the generic behavior of "in body". It coincides with the HTML standard only for well-nested input made of the elements of `safeNames` and custom elements. The admitted names leave out every element for which the standard closes or moves elements implicitly, ignores the tag, or changes the insertion mode: among others `p`, `li`, `dd`, `dt`, the headings, `a`, `button`, `form`, `nobr`, `col`, the table elements, `select`, `option`, `textarea`, `title`, and the elements of the SVG and MathML namespaces.

The round trip theorem holds for the **serializable** DOMs (`wfList`):

- no two adjacent text nodes, and no empty one;
- no U+0000 in texts and attribute values;
- comments without `-`, `>`, `<`, U+0000 and U+000D;
- elements with admitted names (`safeName`), valid and pairwise distinct attribute names, and no listeners;
- void elements without children;
- raw text elements whose content is at most one text that contains no `<`, U+0000 or U+000D.

## Rendering {#sec-annex-d-ssr-render}

**Templates.** The subset `T` has text runs (a sequence of static texts and expression tags, `run`), elements (`element name attrs children`, whose attributes are `attr name value` with a value that is `bool`, a static text, an expression or a concatenation, or `event name handler`), `ifB test consequent alternate`, `each collection context index body fallback`, and `key expression body`. The executable builds it from the abstract syntax of `SvelteCore` after white space processing ([[ref:sec-cleanfragmentnodes]]), merging adjacent texts and expression tags into runs.

**JavaScript.** JavaScript is not formalized ([[ref:sec-annex-d-core-javascript]]). The model takes a parameter `O : SsrOracle V S` (a value domain `V` and a scope type `S`) with the operations it needs: `eval` (evaluate an expression fragment in a scope, or throw a value), `toStr` (ToString), `toBoolean`, `isNullish`, `iterate` (the items of an each block's collection) and `bindItem` (the scope of an item, with the context pattern and the index bound). Every definition and theorem takes the oracle as a parameter; it is never an axiom. The theorems that involve serialization also assume `O.NoNul`: ToString never yields U+0000, which no serialization can express.

**Evaluation.** `evalList O cl σ ts` evaluates a fragment once in scope `σ`, into a tree `R` of texts, elements and blocks. A text run is the concatenation of its static texts and of ToString of its values, with undefined and null as the empty String. An element has its lowercased name, its attributes in source order with their values (`attrValue`), where an absent attribute has the value `none`, and, when `cl` is true (on the client), the listeners of its event attributes, with the type and capture flag of [[ref:sec-eventattributetarget]]. On the server (`cl` false) the handlers are not evaluated ([[ref:event.server.omitted]]). Absent attributes stay in the tree because hydration removes them from the claimed element ([[ref:hydrate.attribute.repair]]); the server output and the client DOM contain only the present ones (`presentAttrs`). `attrValue` gives:

- for a value without `=`, the empty String, and for a text-only value, the text ([[ref:attr.runtime.static]]);
- for a boolean attribute name with an expression value, the empty String exactly when the value is truthy, and absence otherwise ([[ref:attr.runtime.boolean]], [[ref:attr.server.boolean]]);
- for a boolean attribute name with a concatenated value, the empty String exactly when the concatenation is not empty;
- absence for undefined and null ([[ref:attr.runtime.nullish-removed]], [[ref:attr.server.nullish]]);
- ToString of any other value ([[ref:attr.runtime.stringified]], [[ref:attr.eval.concatenation]]).

This is the attribute that ApplyAttribute ([[ref:sec-applyattribute]]) sets on the client and the attribute that SerializeAttribute ([[ref:sec-serializeattribute]]) writes on the server, for the attributes that admissible templates contain (`attrSem`, below). For other attributes the two may differ, and `attrValue` is only the model's own choice; the theorems do not apply to them.

A block is a marker and a list of items: an `#if` block has one item, its selected branch; an `#each` block has one item per item of the collection, or one item, the fallback, when there are none (undefined and null have none, [[ref:each.collection.nullish]]); a `#key` block has one item, its body.

**Server and client.** From one evaluated tree:

- `srvList` gives the nodes of the server output: texts (an empty text is omitted, as it has no serialization), elements with their present attributes and without listeners, and for each block its marker, its items each followed by a separator comment, and an end comment. `ssrTree` adds the root markers, and `ssrBody` is the serialization of `ssrTree` ([[ref:sec-rendercomponent]]).
- `domList` gives the DOM that the client mounts: texts (also empty ones), elements with their present attributes and their listeners, and the items of blocks without markers. `mount` is `domList` of the client evaluation (`cl` true).

**Admissible templates.** `tadmList` holds for a template whose server output the model can serialize and parse back, and whose attribute semantics `attrValue` gives:

- no two adjacent runs, and no U+0000 in static texts;
- element names written in lowercase (so that the case-sensitive comparisons of [[ref:markup.void.case-sensitive]] and of the raw text element names agree with the lowercased local name, [[ref:markup.element.lowercase]]) and admitted (`safeName`);
- valid and pairwise distinct lowercased attribute names;
- attributes that `attrSem` admits:
  - the lowercased name is a name of the subset (`plainAttrName`): `id`, `title`, `lang`, `dir`, `role`, `name`, `alt`, `for`, `type`, `placeholder`, `tabindex`, `data-*`, `aria-*`, and the boolean attribute names other than `checked`, `selected`, `autofocus` and `muted`. For these names only steps 10, 12, 13 and 14 of ApplyAttribute and steps 2, 3, 5 and 6 of SerializeAttribute apply. Left out are, among others, `class`, `style`, `value`, `checked`, `selected`, `autofocus`, `muted`, `hidden` (step 1 of SerializeAttribute, [[ref:attr.server.hidden]]), `translate` ([[ref:attr.server.translate]]), `src`, `srcset`, `href`, and the names that start with `xlink` or `on`;
  - on an element that is not a custom element, a value without `=` only for a boolean attribute name, and a text-only value of a boolean attribute name only when it is empty. For the other cases the client and the server of the specification differ ([[ref:sec-annex-d-ssr-findings]]);
  - on a custom element, only a text-only value, for a name written in lowercase that is not a boolean attribute name. The client then sets the attribute to the text ([[ref:sec-setcustomelementdata]], [[ref:ce.data.undefined-primitive]]), as the server writes it. Other values are applied through properties or converted differently ([[ref:ce.data.undefined-object]], [[ref:ce.data.undefined-primitive]]);
- no children for void elements, and a static text without `<`, U+0000 and U+000D for raw text elements.

The executable rejects the attributes whose names are not names of the subset when it reads its input, and event attributes whose value is not a single expression.

## Hydration markers {#sec-annex-d-ssr-markers}

The model uses its own markers, which [[ref:sec-hydration-markers]] leaves implementation-defined: `[` for the root, `#each` items and `#key`, `[0` and `[1` for the consequent and the alternate of `#if`, `[!` for the fallback of `#each`, `|` after each item and `]` for the end. The markers that open a block or the root are those that start with `[`. They are close to those of the reference implementation but not equal to them; the generated tests therefore compare the server output with comments removed.

## Hydration {#sec-annex-d-ssr-hydrate}

`hydrate O σ ts target recover` follows [[ref:sec-hydrate]] and [[ref:sec-hydrateroot]]:

1. find the start marker `[` among the children of the target. Without one, recover by mounting (`recover`, [[ref:api.hydrate.no-output]]) or fail with `hydration_failed` ([[ref:api.hydrate.no-output-no-recover]]);
2. evaluate the template as on the client. An exception recovers or fails in the same way;
3. claim the nodes after the start marker in document order (`claimList`), then expect the end marker. Any other node there is a hydration mismatch ([[ref:hydrate.mismatch.trailing]]).

Claiming an evaluated node:

- A **text** claims a text node and sets its data when it differs ([[ref:hydrate.text.repair]]). When the next node is not a text, it creates a text node with the client value, without a mismatch: the server writes no text node for an empty run, so in the model's own output this happens only for an empty run, but in other HTML the client value may be non-empty. The reference behaves the same for a run made of one expression tag ([[ref:sec-annex-d-ssr-findings]] for runs of several parts).
- An **element** claims an element, claims its children, and must claim all of them. It keeps the element name of the server: the static parts of the template are not compared ([[ref:sec-hydration-repairs]]; what an implementation does with them is implementation-defined, Annex E). It then applies `repairAttrs`: for each attribute of the client, in order, except `src`, `srcset` and the `href` of `link`, which keep their server state ([[ref:attr.runtime.hydration-src]]), a present value that differs from the server value, or that the server did not render, is set, and an absent value (undefined, null, or a falsy value of a boolean attribute) removes the attribute that the server rendered ([[ref:hydrate.attribute.repair]]). This applies to static attributes as well, which is one of the choices that Annex E allows. An attribute that the server rendered and that the client does not render at all (that the element of the template does not have) is kept, as in the reference (Annex E). The element receives the client listeners ([[ref:api.hydrate.interactive]]).
- A **block** claims its opening marker when it is the client's, then its items, each followed by `|`, and its end marker. When the server opened the block with another opening marker (a comment that starts with `[`: another branch, [[ref:if.hydrate.mismatch]], [[ref:each.hydrate.mismatch]]), or rendered another number of items ([[ref:each.hydrate.count]]), the block removes the server content up to the matching end marker and creates its own content. A comment that is not an opening marker is a mismatch.
- Any other difference, such as an element where a text or a block is expected, or a missing node, is a **hydration mismatch** ([[ref:sec-hydration-mismatch]]). `hydrate` then emits `hydration_mismatch` ([[ref:hydrate.mismatch.warning]]) and either mounts again ([[ref:api.hydrate.mismatch-recover]]) or fails ([[ref:api.hydrate.mismatch-no-recover]]).

The result is the hydrated children of the target with a log of the actions taken (claim, set text, set attribute, remove attribute, create text, create block, remove), the children mounted again with the warnings, or an error.

## Theorems {#sec-annex-d-ssr-theorems}

Every theorem is checked by the kernel and listed in `SvelteSSR/Axioms.lean`; none depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The theorems about rendering hold for every oracle `O`. Their hypotheses are satisfiable: the `#guard`s of `SvelteSSR/Examples.lean` and every generated test satisfy them.

**Round trip.** Parsing the serialization of a serializable DOM gives back that DOM, under the parsing model of [[ref:sec-annex-d-ssr-parse]]:

```lean
theorem parse_serialize {L : Type} (ns : List (DNode L)) (h : wfList ns = true) :
    parseHtml (serList ns) = ns
```

**Escaping safety.** The escaped form of any text is read as character tokens only, whatever the text contains, so a value cannot start a tag, a comment or a character reference ([[ref:text.server.escape]]); and a start tag with any attribute values (without U+0000) is read as exactly one start tag with exactly those attributes, so a value cannot end the attribute or the tag ([[ref:attr.server.escape]]). Both are stated on the tokenizer without the input preprocessing, which changes nothing here, since the escaped forms contain no U+000D:

```lean
theorem tokens_escText (d : Str) : run .data (escText d) = d.map .char

theorem tokens_startTag (n : Str) (as : List (Str × Str)) (hn : nameOK n = true)
    (ha : attrsOK as = true) (hr : isRaw n = false) :
    run .data ('<' :: n ++ serAttrs as ++ ['>']) = [.startTag n as false]
```

**Server output.** When the client mounts a template, the server renders it from the same evaluation without listeners (`ssr_of_mount`, from `evalList_server`: a client evaluation that succeeds implies a server evaluation that succeeds with the same tree, without listeners). For an admissible template, parsing the server output gives exactly the server tree, and removing comments and empty texts gives the client DOM without listeners ([[ref:ssr.output.markers]]):

```lean
theorem ssr_parse (hO : O.NoNul) (σ : S) (ts : List T) (hts : tadmList ts = true)
    (dom : List (DNode (Listener V))) (hm : mount O σ ts = .ok dom) :
    ∃ tree body, ssrTree O σ ts = .ok tree ∧ ssrBody O σ ts = .ok body ∧
      parseHtml body = tree ∧
      (normList tree : List (DNode (Listener V))) = normList dom
```

**Hydration of the server output.** For an admissible template, hydrating the parsed server output, with or without `recover`, succeeds without a mismatch. Without its markers, the hydrated DOM is the client DOM, listeners included ([[ref:api.hydrate.adopt]], [[ref:api.hydrate.interactive]]). The only actions are claims and the creation of the empty texts of empty runs: no node is removed or re-created, and no text or attribute is changed:

```lean
theorem hydrate_ssr (hO : O.NoNul) (σ : S) (ts : List T) (hts : tadmList ts = true)
    (dom : List (DNode (Listener V))) (hm : mount O σ ts = .ok dom) (recover : Bool) :
    ∃ body, ssrBody O σ ts = .ok body ∧
      ∃ hd log, hydrate O σ ts (parseHtml body) recover = .hydrated hd log ∧
        stripList hd = dom ∧ adoptOnly log = true
```

**Repairs.** These hold for any server-rendered nodes, not only the model's own output:

- `claim_text_repair`: a text whose server data differs is repaired in place ([[ref:hydrate.text.repair]]).
- `repairAttrs_lookup`: for client attributes with pairwise distinct names (absent ones included), after `repairAttrs` each attribute of the client has the client state, its value or its absence, except an attribute of [[ref:attr.runtime.hydration-src]], which keeps its server state; an attribute that the client does not render at all keeps its server state ([[ref:hydrate.attribute.repair]]):

  ```lean
  theorem repairAttrs_lookup (el : Str) :
      ∀ (cl : List (Str × Option Str)) (sv : List (Str × Str)), (cl.map Prod.fst).Nodup →
        ∀ k, (repairAttrs el sv cl).1.lookup k =
          match cl.lookup k with
          | none => sv.lookup k
          | some o => if keepsServerValue el k = true then sv.lookup k else o
  ```

- `claim_element_repair`: claiming an element succeeds, keeps the server's element name, attaches the client listeners and gives the attributes of `repairAttrs_lookup`.
- `claim_block_repair`: a block whose server opening marker is another opening marker (another branch) is replaced by the client content, removing the server nodes up to the matching end marker ([[ref:if.hydrate.mismatch]], [[ref:each.hydrate.mismatch]]); `claim_block_mismatch`: a comment that is not an opening marker is a hydration mismatch.

The other theorems are lemmas:

- the rules of `Except` (`bind_ok`, `pure_ok`, `map_ok`);
- the tokenizer and tree construction lemmas of `RoundTrip.lean`, among them `steps_node`, `steps_list`, `feed_node`, `feed_list`, `normNL_id` and `isParserVoid_of_safe`;
- admissibility transfer from templates to evaluated trees (`radm_evalNode`, `radm_evalList`) and to server trees (`wf_srvList`);
- `norm_srvList`: the server tree and the client DOM agree up to `normList`;
- the claiming induction `claim_srvNode`, `claim_srvList` and `claim_srvItems`;
- the lookup lemmas of attribute lists used by `repairAttrs_lookup`.

### Not proved {#sec-annex-d-ssr-not-proved}

- **Agreement with the HTML standard.** That `parseHtml` agrees with the HTML parser on serializable DOMs is not proved: the parser is a model ([[ref:sec-annex-d-ssr-parse]]), checked only by the generated tests, which parse the reference output with the parser of the test environment.
- **Hydration of other HTML.** For a server output that differs from the model's own, only the repair theorems above are proved. What `hydrate` gives then is not the client DOM in general: it keeps the element names of the server, the attributes that the client does not render at all, and the server state of `src`, `srcset` and the `href` of `link`, as the specification allows or requires. For HTML that the model itself rendered from the same template with other props, the generator checks on every generated template that `hydrate` gives the client DOM up to the order of attributes, and the generated tests compare the result with the reference ([[ref:sec-annex-d-ssr-tests]]); this is checked, not proved.
- **Updates after hydration.** That a hydrated instance then behaves as a mounted one under updates is assumed, not proved; the client semantics of updates is the subject of [[ref:sec-annex-d-render]]. The generated tests check it against the reference for one update per template.
- **Agreement with the abstract syntax.** That the conversion of `SvelteCore.Node` to `T` in the executable agrees with the static steps of the specification is not proved.

## The executable {#sec-annex-d-ssr-executable}

`svelte-model ssr` ([[ref:sec-annex-d-core-executable]]) reads an object with:

- `fragment`: a list of `SvelteCore.Node` in the JSON form of `SvelteCore`;
- `scope`: an object from names to JSON values, where `{"$undefined": true}` is undefined and `{"$fn": n}` is the function number `n`;
- `exprs`: an object from the text of each expression fragment to a term, `{"lit": value}`, `{"var": name}` or `{"member": [term, key]}`.

Its oracle, `tableOracle`, evaluates a fragment by its term, with the ToString and ToBoolean of ECMA-262 for these values; the context of an each block is an identifier. The items of a collection are the elements of an array ([[ref:each.collection.array]]), the code points of a string ([[ref:each.collection.iterable]]), the properties `0` to `length - 1` of an object with a `length` ([[ref:each.collection.array-like]], for a `length` that is an integer, a Boolean or a string of digits), and none for any other value ([[ref:each.collection.other]]); a function is reported as an error, as its `length` is not modelled. The command writes:

- `body`: the server output;
- `tree`: the server nodes, including the markers;
- `client`: the client DOM;
- `admissible`: whether `tadmList` holds, so that the theorems apply.

Each node is written as `["#text", data]`, `["#comment", data]` or `[name, attributes, listeners, children]`. A thrown value gives `{"exception": value}`.

`svelte-model hydrate` reads the same input, with an optional `html` (the children of the target, as HTML, parsed with `parseHtml`; by default the model's own server output) and `recover` (default true). It writes one of:

- `{"outcome": "hydrated", "dom", "stripped", "log"}`, where `log` lists the actions `claim`, `setText`, `setAttr`, `removeAttr`, `{"createText": data}`, `createBlock` and `{"remove": count}`;
- `{"outcome": "recovered", "dom", "warnings"}`;
- `{"outcome": "failed", "error", "warnings"}`.

## Generated tests {#sec-annex-d-ssr-tests}

`node tools/gen-lean-ssr-tests.js` generates random admissible templates from a seed:

- runs of static texts with `&`, `<`, `>`, quotes, braces, non-ASCII and white space, and expression tags;
- the elements `div`, `span`, `section`, `em`, `strong`, `b`, `i`, `code`, `small`, `label`, `article` and `mark`, with `title`, `id`, `aria-label`, `data-*` and `lang` attributes;
- `br`, `img` and `input`, with `alt`, `type`, `name` and the boolean attributes `disabled`, `required` and `readonly`;
- `style` nested in an element ([[ref:sec-nested-style-elements]]);
- `pre`;
- clickable `span` elements with `onclick` handlers;
- `#if`, `#each` with object or primitive items, index and fallback, and `#key`.

Values come from props (strings, numbers, Booleans, null, undefined, arrays and objects) and from literals. Each template also gets an **update**: new values for its props, of the same kinds, drawn from a separate random stream so that the templates of a seed do not depend on it. For each template the generator writes `main.svelte` and asks the executable for the server output and the client DOM, for the props and for the update. It checks two properties of the model on that template: that `hydrate` of the model's own output gives the client DOM (`hydrate_ssr`), and that `hydrate` with the update, over the server output of the original props, gives the client DOM of the update, up to the order of attributes.

The component exports, besides its template, an object `api` with `hydrate`, `mount`, `unmount`, `flushSync`, the component itself and a function that wraps the props in `$state`, so that the test can create more instances. Each test (kind `runtime`, modes `client`, `server` and `hydrate`) checks:

- in the client and hydrate modes, that the DOM, compared as a tree with exact text data, equals the model's client DOM, and that clicking the elements with handlers logs their handlers in document order;
- in the client mode, that a second instance mounted with reactive props has the model's DOM, and after the props change to the update, the model's DOM for the update;
- in the hydrate mode, that a second instance hydrated with reactive props over a copy of the server output keeps every element of the copy ([[ref:api.hydrate.adopt]]) and has the model's DOM, and that after the props change to the update it has the model's DOM for the update ([[ref:api.hydrate.interactive]]);
- in the hydrate mode, that a third instance hydrated with the update over a copy of the server output of the original props has the model's DOM for the update. When the model's hydration of that HTML only claims nodes and repairs texts and attributes, the test also checks that every element is kept ([[ref:hydrate.text.repair]], [[ref:hydrate.attribute.repair]]);
- in the server mode, that the body equals the model's server output up to comments and white space (`ssrHtml`), and that parsing the body as HTML gives exactly the model's client DOM.

The harness fails a client or hydrate run that emits a runtime warning, at the levels that check warning codes, so the tests also check that these hydrations emit no `hydration_mismatch`. Boolean attributes get their values from props only, never from literals, since the serialized value of a literal is unspecified ([[ref:attr.server.boolean]]), and their values never include the empty String ([[ref:sec-annex-f-attr-boolean-empty]]).

`--count` (default 40) and `--seed` (default 1) select the templates, `--out` the directory, and `--clean` removes the previously generated tests. The generator prints how many updates made the model's hydration set texts, set or remove attributes, create texts, or re-render blocks. The suite holds 40 tests of seed 1, and they run with `node tests/harness/run.js suite/90-formal-ssr`.

`--edge --out DIR` writes hand-written cases outside the generated subset instead, which document [[ref:sec-annex-d-ssr-findings]]. They are not part of the suite.

## Findings {#sec-annex-d-ssr-findings}

Running the model against the reference implementation (5.59.2) gave these differences. None is listed in Annex F yet. The first four were found with the `--edge` cases; the fifth with generated templates of seeds 2 to 8, where 3 of 420 tests fail (`gen-02-005`, `gen-02-035` and `gen-08-057`). All five are reproduced; findings 3 and 4 need a decision on the specification before they can become Annex F entries.

1. **U+000D in text.** The reference server does not escape U+000D. The HTML parser turns it into U+000A, so parsing the server output of `{v}` with `v = 'a\rb'` gives the text `a\nb`, which violates [[ref:text.server.escape]]. Hydration then repairs the text ([[ref:hydrate.text.repair]]). The same holds for a constant expression that the reference folds into its template.
2. **U+000D in attribute values.** EscapeAttribute of [[ref:sec-serializeattribute]] does not escape U+000D, so the reference conforms to [[ref:attr.server.serialize]]. Still, parsing the output gives U+000A in place of U+000D, so the HTML that parsing yields is not the HTML that the client renders ([[ref:ssr.output.markers]]). This is a gap of the specification; escaping U+000D as `&#13;` would remove the difference, as the model does.
3. **Leading line feed in `pre`.** When the content of a `pre` element starts with a line feed that comes from an expression, the reference writes it directly after the start tag, and the parser drops it, so the text after parsing differs from the client text ([[ref:text.server.escape]]). [[ref:sec-annex-f-textarea-newline]] is the same defect for `textarea`. Unlike `textarea` ([[ref:html.textarea.server]]), `pre` has no requirement on the server output, and [[ref:markup.whitespace.pre-newline]] ("a single line feed at the start of the content of a `pre` … MUST NOT be part of the content, as in the HTML parser") can be read as requiring the client to drop such a line feed too. The specification has to say which reading holds before this is a defect of the server or of the client.
4. **Boolean attribute names on elements without the property.** For `div disabled={v}`, the reference client assigns the property `disabled` of the `div`. A `div` has no such property, so no attribute is set, while the server writes `disabled=""` and hydration keeps it. This violates [[ref:attr.runtime.boolean]] as written, which covers every HTML element that is not a custom element. Since the documentation describes boolean attributes of the elements that have them, the better resolution may be to narrow [[ref:attr.runtime.boolean]] to elements that have the property, rather than to report a defect. The generated tests put boolean attributes on `input` only.
5. **Empty multi-part text runs.** A text run of several parts that is empty on the server gets no text node, and the client then fails to hydrate the nodes around it: it reports `hydration_mismatch` and mounts again, which violates [[ref:api.hydrate.adopt]]. This happens both before a sibling element, as in `<div>{a}{b}<code>{c}</code></div>` with `a`, `b` and `c` empty, and when the run is the last child, as in `<article><span>x</span>{a}{b}</article>` with `a` undefined and `b` empty. The client asks for a missing text node to be created only for a run of a single expression tag (in `packages/svelte/src/compiler/phases/3-transform/client/visitors/shared/fragment.js`, `const is_text = sequence.length === 1;`, from commit 23bce2da20, "feat: skip static nodes (#12914)", read from the blame and not bisected); the shorter `<div>{a}<code>{c}</code></div>` hydrates.

The model also showed edge cases that it leaves out of its subset rather than tests:

- **Attribute names that differ only in case.** `a={1} A={2}` compiles; the server writes both, the parser keeps the first, and the client keeps the last.
- **`</script>` in nested script content.** A static text that contains `</script>` in a nested `script` element ends the element early when the server output is parsed.
- **Static values of boolean attributes, and attributes without a value.** Read literally, SerializeAttribute ([[ref:sec-serializeattribute]]) writes `disabled=""` for the static `disabled="false"` (step 5) and `title="true"` for a `title` attribute without a value (step 6, since EvaluateAttributeValue gives true), while the client sets the static text, or the empty String ([[ref:attr.runtime.static]]). The reference most likely writes the static text and the empty String, but this was not verified. The subset leaves these attributes out (`attrSem`); the owner of [[ref:sec-attribute-runtime-server]] should decide whether SerializeAttribute needs a rule for static values.

## Simplifications {#sec-annex-d-ssr-simplifications}

- **Own rendering semantics.** The model evaluates its subset directly and does not use `SvelteRender`. Its client DOM is a function of the scope, not an instance; updates are not modelled.
- **Pure oracle, shared by the client and the server.** Template expressions have no side effects observable by the template, each expression is evaluated once per render, and the client and the server use the same oracle, including ToString for every value. So a difference between the client and the server that the specification allows, such as the hint used for the expression chunks of an attribute value with several chunks ([[ref:attr.eval.concatenation]], Annex E), cannot occur in the model.
- **Evaluate, then claim.** Hydration evaluates the whole template before it claims nodes, where the runtime interleaves the two. For a pure oracle the result is the same, but an exception thrown during hydration is reported before any node is claimed.
- **No node identity.** The model returns DOM values. That hydration keeps the server-rendered nodes is expressed by the log of actions (`adoptOnly`), not by identities; the generated tests check identities against the reference.
- **Client anchors.** The comments and empty texts that the client inserts as anchors of blocks are not modelled; `mount` returns the DOM without them, which is what the tests compare.
- **HTML namespace only, admitted names only.** Only the elements of `safeNames` and custom elements, written in lowercase, are admitted ([[ref:sec-annex-d-ssr-parse]]), and only the attributes that `attrSem` admits ([[ref:sec-annex-d-ssr-render]]).
- **Custom elements are not defined.** The model has no custom element registry: it admits on custom elements only static texts of non-boolean names, for which a defined element with a reflecting setter and an element that is not defined give the same attribute. A defined element with its own setter of that name may differ.
- **Subset of the template language.** Keyed `#each` blocks, `#await`, `@html`, `@const`, snippets, render tags, components, special elements, spread attributes, directives, bindings and attachments are not modelled. Neither are `class`, `style`, `value`, `checked` and the other attributes outside `plainAttrName`.
- **White space.** The fragment is taken after [[ref:sec-cleanfragmentnodes]]; the executable does not apply it.
- **Escaping beyond the specification.** U+000D is escaped as `&#13;` in texts and attribute values, and a `pre` element whose content starts with a line feed gets an extra one ([[ref:sec-annex-d-ssr-findings]]).
- **Unserializable content.** U+0000 is excluded (`O.NoNul`, `noNul`): the parser drops it from text and replaces it in attribute values, so no serialization expresses it. Raw text content contains no `<` and no U+000D, and comment data contains no `-`, `>` and `<`.
- **Static parts.** Hydration keeps the element names of the server and applies the client values of static attributes and static texts like those of dynamic ones; both are choices that Annex E allows ([[ref:sec-hydration-repairs]]).
- **Repairs at block level.** A difference of opening marker or of item count makes the whole block render again. The runtime may keep the items of an `#each` block that the server did render, but the resulting DOM is the same. A node left over inside an element is a hydration mismatch.
- **Markers.** The model's markers ([[ref:sec-annex-d-ssr-markers]]) are not those of the reference implementation.
