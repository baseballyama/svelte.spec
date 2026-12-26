#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-17-styling-07) for what scoped selectors match, with
 * `:global`, `:root` and nesting (css.scope.descendant, sec-scoped-styles-global, sec-scoped-styles-nesting), from the
 * Lean model (`svelte-model css-match`, formal/lean/SvelteStyle/Pkg17Styling07Command.lean), which runs `pruneU` and
 * `effectiveG`, the definitions that the theorems of formal/lean/SvelteStyle/Pkg17Styling07*.lean are about.
 *
 * Each case is a page with elements of the component and of others (child components, a component around own
 * elements, `{@html ...}`) and a style sheet in which `@` is replaced by a declaration of its own and a `z-index`.
 * The test compares, for the document element and every element of the page, the declarations that apply and the rule
 * that wins with those of the model. `!` stands before every complex selector that is reported; the script fails if the
 * model does not report exactly these.
 *
 * The elements that `:root:has(...)` and what follows it name are in one element: otherwise the reference reports the
 * selector as unused (Annex F).
 *
 * Not generated, because the reference differs from the specification (reported by the package): `:global(.a):global(.b)`;
 * `:root` with a class or before other relative selectors in the arguments of `:not(...)`, and `:root.x:has(p)`; and
 * `:global(.x):has(p)`, of which the text of css.global.fn-compound and ApplySelector disagree.
 *
 *   node tools/lean-packages/17-styling-07.js           write the tests
 *   node tools/lean-packages/17-styling-07.js --check   compare them with the files, write nothing
 *
 * SVELTE_MODEL_BIN names another svelte-model than formal/lean/.lake/build/bin/svelte-model.
 */
import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const ROOT = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../..",
);
const OUT = path.join(ROOT, "tests/suite/90-formal-pkg-17-styling-07");
const BIN = path.resolve(
  process.env.SVELTE_MODEL_BIN ??
    path.join(ROOT, "formal/lean/.lake/build/bin/svelte-model"),
);
const check = process.argv.includes("--check");

// ---- pages: source text, `SvelteStyle.Node` and `DomNode` --------------------------------------------

/** What a page is made of: its files, the numbers of its elements, and its components. */
class Page {
  id = 0;
  /** @type {Map<string, string>} */
  files = new Map();
  /** The name of the component with the source text `text`. @param {string} text */
  component(text) {
    for (const [name, t] of this.files) if (t === text) return name;
    const name = `C${this.files.size}`;
    this.files.set(name, text);
    return name;
  }
}
/** @typedef {{ html: (p: Page) => string, json: (p: Page) => any, dom: () => any }} El  `dom` runs after `json` */

/** @param {string} name `p.a.b`: an element name and classes */
const parse = (name) => {
  const [tag, ...classes] = name.split(".");
  const cls = classes.length ? classes.join(" ") : null;
  return {
    tag,
    cls,
    open: cls === null ? `<${tag}>` : `<${tag} class="${cls}">`,
  };
};
/** An element of the component. @param {string} name @param {...El} kids @returns {El} */
const el = (name, ...kids) => {
  const { tag, cls, open } = parse(name);
  let own = -1;
  return {
    html: (p) => `${open}${kids.map((k) => k.html(p)).join("")}</${tag}>`,
    json: (p) => {
      own = p.id++;
      return {
        el: {
          id: own,
          tag,
          attrs:
            cls === null
              ? []
              : [{ attr: { name: "class", v: { text: { s: cls } } } }],
          kids: kids.map((k) => k.json(p)),
        },
      };
    },
    dom: () => ({ mk: { tag, cls, own, kids: kids.map((k) => k.dom()) } }),
  };
};
/** An element that is not of the component. @param {string} name @param {...any} kids */
const other = (name, ...kids) => {
  const { tag, cls, open } = parse(name);
  return {
    text: `${open}${kids.map((k) => k.text).join("")}</${tag}>`,
    dom: { mk: { tag, cls, own: null, kids: kids.map((k) => k.dom) } },
  };
};
/** A child component that renders `o`. @param {any} o @returns {El} */
const child = (o) => ({
  html: (p) => `<${p.component(`${o.text}\n`)} />`,
  json: () => ({ comp: { kids: [] } }),
  dom: () => o.dom,
});
/** `{@html ...}` that renders `o`. @param {any} o @returns {El} */
const raw = (o) => ({
  html: () => `{@html ${JSON.stringify(o.text).replaceAll('\\"', "'")}}`,
  json: () => "html",
  dom: () => o.dom,
});
/** A component that renders the elements `kids` in an element of its own. @param {string} name @param {...El} kids @returns {El} */
const wrap = (name, ...kids) => {
  const { tag, cls, open } = parse(name);
  return {
    html: (p) => {
      const c = p.component(
        `<script>\n\tlet { children } = $props();\n</script>\n\n${open}{@render children()}</${tag}>\n`,
      );
      return `<${c}>${kids.map((k) => k.html(p)).join("")}</${c}>`;
    },
    json: (p) => ({ comp: { kids: kids.map((k) => k.json(p)) } }),
    dom: () => ({
      mk: { tag, cls, own: null, kids: kids.map((k) => k.dom()) },
    }),
  };
};

/** A component that renders `o` and not its content `kids`. @param {any} o @param {...El} kids @returns {El} */
const drop = (o, ...kids) => ({
  html: (p) => {
    const c = p.component(`${o.text}\n`);
    return `<${c}>${kids.map((k) => k.html(p)).join("")}</${c}>`;
  },
  json: (p) => ({ comp: { kids: kids.map((k) => k.json(p)) } }),
  dom: () => o.dom,
});

// ---- cases -----------------------------------------------------------------------------------------

/** @type {{ name: string, req: string[], what: string, els: El[], css: string }[]} */
const CASES = [
  {
    name: "descendant",
    req: ["css.scope.descendant"],
    what: "every scoped relative selector needs an element that bears the scope, also before the last combinator",
    els: [
      el("div", el("p"), child(other("p")), raw(other("p"))),
      wrap("div", el("p"), el("section", el("p"))),
      child(other("div", other("p"))),
      el("div", wrap("section", el("p"))),
      el("div", el("section", el("p"))),
      child(other("div")),
      el("p"),
    ],
    css: `
	div p { @ }
	div > p { @ }
	section p { @ }
	div section p { @ }
	div + p { @ }
	div section > p { @ }`,
  },
  {
    name: "descendant-pseudo",
    req: ["css.scope.descendant", "css.nesting.implicit"],
    what: "the same in nested rules and in the arguments of :is(...), :where(...), :has(...) and :not(...)",
    els: [
      el("div", el("p"), child(other("b"))),
      wrap("div", el("p")),
      el("div", el("b")),
      el("q", child(other("div", other("p")))),
    ],
    css: `
	div { p { @ } > p { @ } }
	p:is(div p) { @ }
	:where(div > p) { @ }
	div:has(b) { @ }
	p:not(div p) { @ }
	:is(div) :is(p) { @ }`,
  },
  {
    name: "fn",
    req: ["css.global.fn"],
    what: ":global(...) matches its argument as written, in any component, and the other relative selectors stay scoped",
    els: [
      el("div", el("p"), child(other("p.a")), raw(other("p.b", other("i")))),
      wrap("div.a", el("p"), el("section", child(other("p")))),
      child(other("p.a", other("i.a"))),
    ],
    css: `
	:global(p) { @ }
	div :global(p) { @ }
	div > :global(p) { @ }
	:global(.a) p { @ }
	:global(.a) > :global(p) { @ }
	:global(.a p) { @ }
	div :global(p i) { @ }
	:global(body) p { @ }
	section :global(p):not(.a) { @ }
	:global(p):not(.a):not(.b) { @ }`,
  },
  {
    name: "fn-args",
    req: ["css.global.fn", "css.global.fn-list"],
    what: ":global(...) in the arguments of pseudo-classes matches its argument as written, in any component, and the other relative selectors there stay scoped",
    els: [
      el("div", el("p"), child(other("p.a", other("i")))),
      wrap("div.a", el("p", child(other("i.a"))), child(other("section", other("p")))),
      child(other("div.a", other("p"))),
      el("section", el("div", el("p.a", el("i")))),
      wrap("section", el("div", el("p"))),
    ],
    css: `
	p:is(:global(.a) p) { @ }
	p:is(:global(div > p, .a)) { @ }
	p:where(section :global(.a)) { @ }
	p:has(> :global(i)) { @ }
	p:has(> :global(i.a, b)) { @ }
	p:not(:global(.a) p) { @ }
	p:not(:global(.a, .b)) { @ }
	div:has(:global(p.a) > i) { @ }
	:global(p):not(section p) { @ }`,
  },
  {
    name: "fn-compound",
    req: ["css.global.fn-compound"],
    what: ":global(...) beside other simple selectors is replaced by its argument, and the compound selector stays scoped",
    els: [
      el("p.a", el("b")),
      el("p", child(other("b"))),
      child(other("p.a", other("b"))),
      el("q.a.c", child(other("i.b"))),
      el("q.a.b"),
      raw(other("q.a.c", other("i.b"))),
    ],
    css: `
	p:global(.a) { @ }
	:global(.a).c { @ }
	:global(p).a b { @ }
	p:global(.a) :global(b) { @ }
	q:global(.a):global(.c) { @ }
	q:global(.a):not(.b) { @ }
	q:global(.a .b) { @ }
	:is(q, p):global(.a) { @ }`,
  },
  {
    name: "fn-list",
    req: ["css.global.fn-list"],
    what: "a single :global(...) with a list matches each of its arguments, everywhere",
    els: [
      el("p"),
      child(other("p.a")),
      child(other("div", other("i.a"), other("q"))),
      el("div", el("q"), child(other("q.a"))),
      el("q", child(other("b", other("i")))),
      wrap("div", el("q")),
    ],
    css: `
	:global(p, .a) { @ }
	:global(p.a, div .a, div > q) { @ }
	div { :global(q, i) { @ } }
	div { > :global(.b, q.a) { @ } }
	q:has(:global(b i, u)) { @ }
	q:is(:global(div q, u)) { @ }`,
  },
  {
    name: "block",
    req: ["css.global.block"],
    what: "the rules in :global { ... } are global, at every depth",
    els: [
      el("p.a", el("b")),
      child(other("p.a.c", other("b"))),
      raw(other("div", other("p", other("b")))),
      el("div", el("p.a.c")),
    ],
    css: `
	:global {
		p { @ }
		div p { @ }
		.a {
			&.c { @ }
			b { @ }
			> b { @ }
			div & { @ }
		}
		@media all {
			b { @ }
		}
		p:not(.c):has(b) { @ }
	}`,
  },
  {
    name: "block-in-block",
    req: ["css.global.block", "css.global.block-prefixed"],
    what: "a :global { ... } in the block of a global block rule counts as its contents, and :global in the selectors of nested rules changes nothing",
    els: [
      el("div", el("p"), child(other("p.a", other("i")))),
      child(other("div", other("p.a", other("i")))),
    ],
    css: `
	:global {
		:global {
			html { @ }
			p { @ }
			div > .a { @ }
		}
		@media all {
			:global { i { @ } }
		}
		p {
			:global { i { @ } }
			:global.a { @ }
		}
		div :global { p { @ } }
		div :global(p) { @ }
	}
	div :global {
		:global { p { @ } }
		:global(.a) { i { @ } }
	}`,
  },
  {
    name: "block-prefixed",
    req: ["css.global.block-prefixed"],
    what: "in X :global { ... } X is scoped, and the rules are nested rules of X without a scope",
    els: [
      el("div", el("p"), child(other("p.a", other("i")))),
      child(other("div", other("p.a", other("i")))),
      wrap("div", el("p", child(other("i"))), el("q", raw(other("i")))),
      el("div.a", el("p", el("q", el("i")))),
    ],
    css: `
	div :global {
		p { @ }
		& > p { @ }
		&.a { @ }
		.a { i { @ } }
	}
	p :global, q :global { i { @ } }
	div p :global { i { @ } }
	!.zz :global { p { @ } }`,
  },
  {
    name: "block-inline",
    req: ["css.global.block-inline"],
    what: "in X :global Y only X is scoped, and X :global.y is X.y",
    els: [
      el("div", el("p"), child(other("p.a", other("i")))),
      child(other("div.a", other("p.a", other("i")))),
      el("div.a", child(other("q", other("p")))),
      wrap("div.a", el("p", el("i"))),
    ],
    css: `
	div :global p { @ }
	div :global .a i { @ }
	div :global q > p { @ }
	div :global.a { @ }
	div :global.a q > p { @ }
	div :global p:not(.a) { @ }
	p :global i { @ }
	p :global:has(i) { @ }`,
  },
  {
    name: "block-nested",
    req: ["css.global.block-nested"],
    what: ":global at the start of a nested rule stands for the elements of the parent rule, and what follows is not scoped",
    els: [
      el("div.x", el("p"), child(other("p.a", other("i")))),
      el("div", child(other("q.x", other("p", other("i"))))),
      child(other("div.x", other("p.a"))),
      wrap("div.x", el("p")),
    ],
    css: `
	div {
		:global.x { @ }
		:global.x p { @ }
		:global { p { @ } &.x { @ } }
		:global p { @ }
		:global.x > .a { @ }
		:global.a, :global.x > p { i { @ } & { @ } }
		p { :global { & { @ } } }
	}`,
  },
  {
    name: "root",
    req: ["css.global.root"],
    what: ":root is not scoped, what follows it and its arguments are, and scoping adds no specificity to :root:has(...)",
    els: [el("div", el("p", el("b")), child(other("p", other("b"))), el("q"))],
    css: `
	:root { @ }
	:root:has(p b) { @ }
	:global(:root:has(p b)) { @ }
	:root p { @ }
	:root:global(.zz) p { @ }
	:root:global(:not(.zz)) p { @ }
	:root:has(q) p { @ }
	:root:has(p):has(q) > :global(body) { @ }
	:root { p { @ } :global(p) { @ } }`,
  },
  {
    name: "root-foreign-argument",
    req: ["css.global.root", "css.scope.descendant"],
    what: "the arguments of :root:has(...) are scoped: an element of another component does not count",
    els: [
      el(
        "section",
        drop(other("div", other("p")), el("p")),
        el("b", drop(other("i"), el("i"))),
        el("u"),
      ),
    ],
    css: `
	:root:has(p) { @ }
	:root:has(b i) u { @ }
	:root:has(b > :global(i)) { @ }
	:root:has(section u) { @ }
	:root:not(:has(p)) u { @ }`,
  },
  {
    name: "host",
    req: ["css.global.root"],
    what: ":host and the view-transition pseudo-elements are kept, and what follows :host is scoped",
    els: [el("p")],
    css: `
	:host { @ }
	:host p { @ }
	::view-transition { @ }
	::view-transition-old(root) { @ }
	p { @ }`,
  },
  {
    name: "nesting-scope",
    req: ["css.nesting.scope"],
    what: "a relative selector with & is matched through the parent rule, scoped there or not, and adds no scope requirement",
    els: [
      el("p.a", el("b")),
      el("p", child(other("b"))),
      child(other("p.a", other("b"))),
      wrap("div", el("p.a")),
      child(other("q.c.a")),
    ],
    css: `
	p {
		&.a { @ }
		&:not(.a) { @ }
		& b { @ }
		& { @ }
		:global(div) & { @ }
	}
	:global(.c) {
		&.a { @ }
		& { @ }
	}
	p, :global(.c) {
		&.a { @ }
	}`,
  },
  {
    name: "nesting-implicit",
    req: ["css.nesting.implicit"],
    what: "a nested selector without & is a scoped descendant of the elements of the parent rule, or related to them by its combinator",
    els: [
      el("div", el("p"), child(other("p")), el("section", el("p", el("b")))),
      wrap("div", el("p", el("b"))),
      el("p"),
    ],
    css: `
	div {
		p { @ }
		> p { @ }
		+ p { @ }
		section { p { @ } }
		:is(p) b { @ }
		@media all { b, section > p { @ } }
	}
	:global(div) {
		p { @ }
		> p { @ }
	}`,
  },
];

// ---- the model ------------------------------------------------------------------------------------

/** Properties whose computed value jsdom gives as declared, none of them inherited. @type {[string, string][]} */
const PROPS = [
  ["border-top-style", "dotted"],
  ["border-right-style", "dotted"],
  ["border-bottom-style", "dotted"],
  ["border-left-style", "dotted"],
  ["float", "left"],
  ["clear", "both"],
  ["position", "relative"],
  ["table-layout", "fixed"],
  ["vertical-align", "top"],
  ["margin-top", "3px"],
  ["margin-right", "3px"],
  ["margin-bottom", "3px"],
  ["margin-left", "3px"],
];

const cases = CASES.map((c) => {
  let k = 0;
  const css = `${c.css.replaceAll("@ }", () => {
    if (k >= PROPS.length)
      throw new Error(`${c.name}: more rules than properties`);
    const [p, v] = PROPS[k++];
    return `${p}: ${v}; z-index: ${k}; }`;
  })}\n`;
  /** @type {number[]} */
  const marks = [];
  let sheet = "";
  for (const ch of css) {
    if (ch === "!") marks.push(sheet.length);
    else sheet += ch;
  }
  const page = new Page();
  const markup = c.els.map((e) => e.html(page)).join("\n");
  const template = c.els.map((e) => e.json(page));
  const mk = (/** @type {string} */ tag, /** @type {any[]} */ kids) => ({
    mk: { tag, cls: null, own: null, kids },
  });
  const dom = mk("html", [
    mk("body", [
      mk(
        "main",
        c.els.map((e) => e.dom()),
      ),
    ]),
  ]);
  return {
    ...c,
    props: PROPS.slice(0, k),
    sheet,
    marks,
    markup,
    template,
    dom,
    components: page.files,
  };
});
/** @type {any[]} */
const results = JSON.parse(
  execFileSync(BIN, ["css-match"], {
    input: JSON.stringify(
      cases.map((c) => ({
        content: c.sheet,
        template: c.template,
        literals: [],
        dom: c.dom,
        prop: "z-index",
      })),
    ),
    encoding: "utf8",
  }),
);

// ---- the tests ------------------------------------------------------------------------------------

/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, i) => {
  const r = results[i];
  const fail = (/** @type {string} */ why) => {
    throw new Error(`${c.name}: ${why}: ${JSON.stringify(r)}`);
  };
  if (r.syntaxError || !r.distinct || !r.unique || r.errors.length)
    fail("not a style sheet of the model");
  if (JSON.stringify(r.warnings) !== JSON.stringify(c.marks)) {
    const at = (/** @type {number[]} */ l) =>
      l.map((n) => JSON.stringify(c.sheet.slice(n, n + 12))).join(" ");
    fail(
      `the model reports ${at(r.warnings)} and the marks are at ${at(c.marks)}`,
    );
  }
  const names = c.props.map(([p]) => p);
  /** The rules, counted from 1, that apply, and the one whose `z-index` wins (0 for none). @param {any} e */
  const row = (e) => [
    e.props
      .filter((/** @type {string} */ p) => names.includes(p))
      .map((/** @type {string} */ p) => names.indexOf(p) + 1)
      .sort((/** @type {number} */ a, /** @type {number} */ b) => a - b),
    e.wins
      ? names.indexOf(
          e.wins.find((/** @type {string} */ p) => names.includes(p)),
        ) + 1
      : 0,
  ];
  const rows = r.elements.map(row);
  if (rows[1][0].length || rows[2][0].length) {
    if (c.name !== "root")
      fail("a rule applies to the body or the mount target");
  }
  const script = c.components.size
    ? `<script>\n${[...c.components.keys()].map((n) => `\timport ${n} from './${n}.svelte';`).join("\n")}\n</script>\n\n`
    : "";
  files.set(
    `${c.name}/main.svelte`,
    `${script}${c.markup}\n\n<style>${c.sheet}</style>\n`,
  );
  for (const [n, text] of c.components)
    files.set(`${c.name}/${n}.svelte`, text);
  const description = c.what[0].toUpperCase() + c.what.slice(1);
  files.set(
    `${c.name}/test.js`,
    `// Generated by tools/lean-packages/17-styling-07.js from the Lean model of what scoped selectors match
// (formal/lean/SvelteStyle/Pkg17Styling07*.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

/** For the document element, then each element of the page in document order: the rules that apply, counted from 1, and the
 *  one whose z-index wins (0 for none). */
const expected = [
${[rows[0], ...rows.slice(3)].map((x) => `\t${JSON.stringify(x)}`).join(",\n")}
];
/** Each rule sets one property, in order, and its number as the z-index. */
const PROPS = ${JSON.stringify(c.props)};

export default defineTest({
	spec: ${JSON.stringify(c.req)},
	description: ${JSON.stringify(`${description} (client and hydrate only: server rendering has no computed styles)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	warnings: ${JSON.stringify(c.marks.map(() => "css_unused_selector"))},

	test({ target, assert, window }) {
		const actual = [window.document.documentElement, ...target.querySelectorAll('*')].map((el) => {
			const style = window.getComputedStyle(el);
			const rules = PROPS.flatMap(([p, v], i) => (style.getPropertyValue(p) === v ? [i + 1] : []));
			return [rules, Number(style.getPropertyValue('z-index')) || 0];
		});
		assert.deepEqual(actual, expected);
	}
});
`,
  );
  if (process.env.SHOW)
    console.log(
      c.name,
      r.effective
        .map(
          (/** @type {string} */ e, /** @type {number} */ n) =>
            `\n  ${n + 1} ${e}   ${rows.map((/** @type {any} */ x, /** @type {number} */ m) => (x[0].includes(n + 1) ? m : "")).filter(String)}`,
        )
        .join(""),
    );
});

if (check) {
  /** @type {string[]} */
  const problems = [];
  const found = fs.existsSync(OUT)
    ? fs
        .readdirSync(OUT, { recursive: true, withFileTypes: true })
        .filter((e) => e.isFile())
        .map((e) => path.relative(OUT, path.join(e.parentPath, e.name)))
    : [];
  for (const [name, text] of files) {
    if (!found.includes(name)) problems.push(`missing: ${name}`);
    else if (fs.readFileSync(path.join(OUT, name), "utf8") !== text)
      problems.push(`different: ${name}`);
  }
  for (const name of found)
    if (!files.has(name)) problems.push(`extra: ${name}`);
  if (problems.length) {
    console.error(problems.join("\n"));
    process.exit(1);
  }
  console.log(`${cases.length} tests are up to date`);
} else {
  fs.rmSync(OUT, { recursive: true, force: true });
  for (const [name, text] of files) {
    fs.mkdirSync(path.dirname(path.join(OUT, name)), { recursive: true });
    fs.writeFileSync(path.join(OUT, name), text);
  }
  console.log(`wrote ${cases.length} tests`);
}
