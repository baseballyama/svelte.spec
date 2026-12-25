#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-11-bindings-02) for the early errors of the
 * bind directive (sec-bind-directive-early-errors) from the Lean model
 * (formal/lean/SvelteStatic/Pkg11Bindings02*.lean). The theorems are on `check`, and `checked_iff`
 * carries them to the function that the command `svelte-model pkg-08-async-01` runs, which this
 * script calls. What a name denotes in a start tag with `let:` directives comes from `checkLets`, which
 * the command `check-lets` runs (Pkg11Bindings02Lets.lean); every component without an `await` goes
 * through both commands, and the script fails if they differ for a component without a `let:`
 * directive. The names of the tests start with the last part of the requirement:
 *
 * - `<requirement>--*`: a component that breaks the requirement, alone;
 * - `<requirement>--accepted-*`: the forms that the requirement allows, together in one component.
 *
 * The input is that of tools/lean-packages/08-async-01.js: the abstract syntax that the model
 * constructs from its own parse, the oracle answers and the syntax trees of tools/lean-check. Two
 * things are added. The parser of the reference rejects an empty binding name, a text value and a
 * repeated name, so the oracles read these sources with a change that keeps every position (`mask`).
 * And a `(` behind a comment (`(get, set)` after a comment), which convert.js leaves out, is given to the
 * model as the shape of a parenthesized expression.
 *
 * The script fails if the model reports two error codes for a component, because the specification
 * does not order them, and if a case named `accepted` is rejected or another one is accepted.
 *
 * Not generated, because the reference has a known defect (Annex F, the NOTEs of the clause): a
 * `bind:this` directive without a value, `bind:group={window.x}`, and a `{` in a comment before the
 * parentheses of a sequence expression.
 *
 *   node tools/lean-packages/11-bindings-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { convert } from '../lean-check/convert.js';
import { codesInput } from '../lean-check/codes.js';
import { extInput } from '../lean-check/es.js';
import { sideTable, declarations } from '../lean-check/unified.js';
import { run } from '../lean-check/unified-run.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-11-bindings-02';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');

const RUNES = { runes: true };
const LEGACY = { runes: false };
const ASYNC = { experimental: { async: true } };

/** @typedef {{ name: string, req: string, source: string, options: any, what: string, mask?: [string, string], also?: string, lets?: boolean }} Case */
/** @type {Case[]} */
const cases = [];

const SETUP = "let v = 'a', w = 'b';\nlet el, f = (x) => x;\nlet o = { a: 'a', b: { c: 'c' } };\nconst k = { a: 'a' };";
const STATE = "let v = $state('a'), w = $state('b');\nlet el = $state(), f = (x) => x;\nlet o = $state({ a: 'a', b: { c: 'c' } });\nconst k = { a: 'a' };";
const GET = '() => v, (x) => (v = x)';

/**
 * @param {string} req the last part of the requirement id
 * @param {string} name @param {string} markup @param {string} what
 * @param {{ options?: any, mask?: [string, string], also?: string, head?: string, setup?: string, ts?: boolean, lets?: boolean }} [o]
 */
function add(req, name, markup, what, { options = {}, mask, also, head = '', setup, ts, lets } = {}) {
	const runes = options.runes === true || options.experimental;
	const body = (markup.includes('<Child') ? "import Child from './Child.svelte';\n" : '') + head + (setup ?? (runes ? STATE : SETUP));
	cases.push({
		name: `${req}--${name}`,
		req: `bind.early.${req}`,
		source: `<script${ts ? ' lang="ts"' : ''}>\n${body.replace(/^/gm, '\t')}\n</script>\n\n${markup}\n`,
		options,
		what,
		mask,
		also,
		lets
	});
}

// ---- bind.early.missing-name -------------------------------------------------------------------
// on a component: an element also rejects the empty name as an unknown binding name
add('missing-name', 'value', '<Child bind:={v} />', 'a bind directive with an empty name', { mask: ['bind:=', 'bindx='] });
// the model reads the shorthand of an empty name as an unresolved identifier, too (`also`); the source
// text has no identifier, so the empty name is its only error
add('missing-name', 'no-value', '<Child bind: />', 'a bind directive with an empty name and no value', { mask: ['bind: ', 'bindx '], also: 'bind_invalid_value' });

// ---- bind.early.text-value ---------------------------------------------------------------------
for (const [name, tag, text, what] of [
	['unquoted', 'input', 'bind:value=a', 'an unquoted text value'],
	['slash', 'input', 'bind:value=/', 'the value `/` before `>`'],
	['empty', 'input', 'bind:value=""', 'an empty quoted value'],
	['space', 'input', 'bind:value="{v} "', 'white space after the expression tag of a quoted value'],
	['several', 'input', 'bind:value={v}{w}', 'an unquoted value of two expression tags'],
	['several-quoted', 'Child', 'bind:value="{v}{w}"', 'a quoted value of two expression tags, on a component']
])
	add('text-value', name, `<${tag} ${text}${name === 'slash' ? '>' : ' />'}`, what, { mask: ['bind:', 'data-'] });

// ---- bind.early.duplicate ----------------------------------------------------------------------
for (const [name, markup, what, mask] of /** @type {Array<[string, string, string, [string, string]]>} */ ([
	['bindings', '<input bind:value={v} title="x" {...o} bind:value={w} />', 'two bind directives with the same name, with other items between them', ['bind:value={w}', 'bind:valux={w}']],
	['attribute-before', '<input value="a" bind:value={v} />', 'an attribute before a bind directive with its name', ['value="a"', 'valux="a"']],
	['attribute-after', '<Child bind:x={v} x={w} />', 'an attribute after a bind directive with its name, on a component', [' x={w}', ' y={w}']],
	['shorthand', '<Child bind:v {v} />', 'a shorthand bind directive and a shorthand attribute, on a component', [' {v}', '    ']]
]))
	add('duplicate', name, markup, what, { mask });
add(
	'duplicate',
	'accepted-this-case-class-style',
	'<input bind:this={el} bind:this={o.a} bind:this={o.b.c} />\n<input bind:value={v} VALUE="a" class:value={w} style:value={w} />\n<input class:value={w} style:value={w} Value="a" bind:value={v} />\n<Child bind:x={v} bind:X={w} />',
	'`bind:this` three times, names that differ in case, and `class:` and `style:` directives with the name of a binding'
);

// ---- bind.early.expression ---------------------------------------------------------------------
for (const [name, e, what, markup] of /** @type {Array<[string, string, string, string?]>} */ ([
	['optional', 'o?.a', 'an optional chain'],
	['optional-inner', '(o?.b).c', 'a member of an optional chain in parentheses'],
	['optional-chain', 'o?.b.c', 'a member expression in an optional chain', 'Child'],
	['this', 'this', '`this`'],
	['this-member', 'this.a', 'a member of `this`', 'Child'],
	['call', 'f()', 'a call'],
	['call-member', 'f().a.b', 'a member of a member of a call', 'this'],
	['new-member', 'new Date().a', 'a member of a `new` expression'],
	['literal-member', "'a'.b", 'a member of a literal', 'this'],
	['assignment', 'v = w', 'an assignment'],
	['array', '[v]', 'an array literal'],
	['object', '{ a: v }', 'an object literal', 'Child'],
	['operator', 'v + w', 'a binary operator'],
	['conditional', 'w ? v : w', 'a conditional expression'],
	['function', '() => v', 'one function', 'Child'],
	['template-literal', '`a`', 'a template literal'],
	['group', 'o?.a', 'an optional chain with `bind:group`', 'group']
]))
	add(
		'expression',
		name,
		markup === 'Child' ? `<Child bind:x={${e}} />` : markup === 'this' ? `<p bind:this={${e}}></p>` : markup === 'group' ? `<input type="radio" value="a" bind:group={${e}} />` : `<input bind:value={${e}} />`,
		`${what} as the binding expression`
	);
add('expression', 'await', '<input bind:value={await v} />', 'an await expression as the binding expression', { options: ASYNC });
add(
	'expression',
	'accepted',
	['v', '((v))', '/* c */ (v)', 'o.a', '(o).a', '(o.a)', '((o.b)).c', "o['a']", 'o[v]', 'o[f(v)]', 'o[v?.length]', 'o[v, w]'].map((e) => `<input bind:value={${e}} />`).join('\n') +
		'\n<Child bind:x={(o.b).c} bind:v />\n<p bind:this={(o).b[f(1)]}></p>',
	'identifiers and member expressions of identifiers, with parentheses and computed keys'
);

add('expression', 'typescript', '<Child bind:x={(f() as any).a} />', 'a member of a call in a type assertion', { ts: true });
add('expression', 'typescript-optional', '<input bind:value={(o?.a)!} />', 'an optional chain in a non-null assertion', { ts: true });
add('expression', 'special-element', '<svelte:window bind:scrollY={f()} />', 'a call, on `svelte:window`');
add('expression', 'import-meta', '<input bind:value={import.meta.x} />', 'a member of `import.meta`');
add(
	'expression',
	'accepted-typescript',
	['(v as any)', '((v)!)', '(<any>v)', '((v as any) as string)', '(o as any).a', '(o!.b!).c', '(o satisfies any).a'].map((e) => `<input bind:value={${e}} />`).join('\n'),
	'identifiers and member expressions with parentheses around and inside TypeScript-only wrappers',
	{ ts: true }
);

// ---- bind.early.function-arity -----------------------------------------------------------------
add('function-arity', 'three', `<input bind:value={${GET}, 1} />`, 'a sequence expression with three operands');
add('function-arity', 'three-first-parens', `<Child bind:x={(() => v), (x) => (v = x), v} />`, 'three operands, the first in parentheses, on a component');
add('function-arity', 'three-this', `<p bind:this={() => el, (x) => (el = x), f, w}></p>`, 'four operands with `bind:this`');
add(
	'function-arity',
	'accepted',
	`<input bind:value={${GET}} />\n<Child bind:x={() => v, f} />\n<p bind:this={null, (x) => (el = x)}></p>\n<input bind:value={() => (v, w), (x) => (v = x)} />`,
	'sequence expressions with two operands, one with a sequence expression inside'
);

// ---- bind.early.parens -------------------------------------------------------------------------
add('parens', 'one', `<input bind:value={(${GET})} />`, 'a function binding in parentheses');
add('parens', 'two', `<Child bind:x={( ( ${GET} ) )} />`, 'a function binding in two pairs of parentheses, on a component');
add('parens', 'after-comment', `<p bind:this={/* a ( b */ (() => el, (x) => (el = x))}></p>`, 'parentheses after a comment, with `bind:this`');
add('parens', 'line-comment', `<input bind:value={(\n\t// a (\n\t${GET}\n)} />`, 'parentheses with a line comment inside');
add('parens', 'plain-operands', '<input bind:value={(v, w)} />', 'two identifiers in parentheses');
add('parens', 'quoted', `<Child bind:x="{(${GET})}" />`, 'a function binding in parentheses in a quoted value, on a component');
for (const [name, e, what] of [
	['typescript-outside', '((v, w) as any)', 'parentheses outside and inside a type assertion'],
	['typescript-inside', '(v, w)!', 'parentheses inside a non-null assertion']
])
	add('parens', name, `<Child bind:x={${e}} />`, `a sequence expression with ${what}`, { ts: true });
add(
	'parens',
	'accepted',
	`<input bind:value={/* ( */ ${GET}} />\n<input bind:value={\n\t// ((\n\t${GET}\n} />\n<input bind:value={(() => v), (x) => (v = x)} />\n<Child bind:x={((() => v)), ((x) => (v = x))} />`,
	'function bindings with a `(` in a comment before them and with parentheses around the operands'
);

// ---- bind.early.unresolved ---------------------------------------------------------------------
add('unresolved', 'undeclared', '<input bind:value={nothing} />', 'an undeclared name');
add('unresolved', 'global', '<Child bind:x={(undefined)} />', 'a global name in parentheses, on a component');
add('unresolved', 'shorthand', '<Child bind:nothing />', 'a shorthand with an undeclared name');
add('unresolved', 'group', '<input type="radio" value="a" bind:group={nothing} />', 'an undeclared name with `bind:group`');
add('unresolved', 'outside-block', '{#each [1] as item}{item}{/each}\n<input bind:value={item} />', 'an each item after its block', { options: LEGACY });
add('unresolved', 'outside-snippet', '{#snippet s(p)}{p}{/snippet}\n<input bind:value={p} />', 'a snippet parameter outside its block', { options: RUNES });
add('unresolved', 'slots', '<input bind:value={$$slots} />', '`$$slots`, which is no binding', { options: RUNES });
add('unresolved', 'props-legacy', '<Child bind:x={$$props} />', '`$$props`, which is no binding', { options: LEGACY });
add(
	'unresolved',
	'accepted',
	'<input bind:value={nothing.x} />\n<Child bind:x={window.x} bind:y={nothing[v].z} />\n<p bind:this={nothing}></p>\n<p bind:this={(undefined)}></p>\n<Child bind:this={nothing} />\n<input bind:value={$store} />\n<input type="radio" value="a" bind:group={$store} />',
	'members of unresolved names, `bind:this` to an unresolved name, and a store subscription',
	{ head: "import { writable } from 'svelte/store';\nconst store = writable('a');\n" }
);

add('unresolved', 'props-rest-legacy', '<input bind:value={$$restProps} />', '`$$restProps`, which is no binding', { options: LEGACY });
add('unresolved', 'quoted-modifier', '<input bind:value|x="{nothing}" />', 'an undeclared name in a quoted value, with a modifier');
add('unresolved', 'typescript', '<input bind:value={(nothing as any)} />', 'an undeclared name in a type assertion in parentheses', { ts: true });
add('unresolved', 'special-element', '<svelte:document bind:fullscreenElement={nothing} />', 'an undeclared name, on `svelte:document`');
add('unresolved', 'then-in-catch', '{#await f(1) then r}{r}{:catch e}{e}<input bind:value={r} />{/await}', 'the value of a then clause in the catch clause');
add('unresolved', 'own-let', '<Child let:z bind:x={z} />', 'the name of a `let:` directive in the start tag of the component, whose content alone sees it', { options: LEGACY, lets: true });

// ---- bind.early.assignment ---------------------------------------------------------------------
for (const [name, markup, what, o] of /** @type {Array<[string, string, string, any?]>} */ ([
	['const', '<input bind:value={((k))} />', 'a constant in parentheses', { options: RUNES }],
	['const-this', '<p bind:this={k}></p>', 'a constant with `bind:this`', { options: LEGACY }],
	['const-group', '<input type="radio" value="a" bind:group={k} />', 'a constant with `bind:group`'],
	['const-shorthand', '<Child bind:k />', 'a shorthand with the name of a constant'],
	['import', '<input bind:value={tick} />', 'an import', { head: "import { tick } from 'svelte';\n" }],
	['import-namespace', '<Child bind:x={all} />', 'a namespace import, on a component', { head: "import * as all from 'svelte';\n" }],
	['const-tag', '{#if v}{@const c = 1}<input bind:value={c} />{/if}', 'the variable of a const tag'],
	['each-index', '{#each [1] as item, i}<input bind:value={i} />{item}{/each}', 'an each index'],
	['then', '{#await f(1) then r}<input bind:value={r} />{/await}', 'the value of a then clause'],
	['catch', '{#await f(1)}{:catch r}<input bind:value={r} />{/await}', 'the error of a catch clause'],
	['each-item', '{#each [1] as item}<input bind:value={item} />{/each}', 'an each item in runes mode', { options: RUNES }],
	['each-item-pattern', '{#each [o] as { a, ...rest }}<Child bind:rest />{a}{/each}', 'the rest name of an each context in runes mode', { options: RUNES }],
	['snippet-parameter', '{#snippet s(p)}<input bind:value={p} />{/snippet}', 'a snippet parameter in runes mode', { options: RUNES }],
	['snippet-parameter-legacy', '{#snippet s({ p })}{#if p}<Child bind:x={p} />{/if}{/snippet}', 'a destructured snippet parameter in legacy mode', { options: LEGACY }],
	['snippet-parameter-group', '{#snippet s(p)}<input type="radio" value="a" bind:group={p} />{/snippet}', 'a snippet parameter with `bind:group`', { options: RUNES }],
	['props-id', '<input bind:value={id} />', 'the variable of `$props.id()` declared with let', { options: RUNES, setup: 'let id = $props.id();' }],
	['props-id-const', '<input bind:value={id} />', 'the variable of `$props.id()` declared with const', { options: RUNES, setup: 'const id = $props.id();' }],
	['each-index-keyed', '{#each [1] as item, i (item)}<input bind:value={i} />{/each}', 'an index of a keyed each block'],
	['const-tag-pattern', '{#if v}{@const { a: c } = k}<Child bind:c />{/if}', 'a name in the pattern of a const tag, on a component'],
	['then-pattern', '{#await f(k) then { a }}<input bind:value={a} />{/await}', 'a name in the pattern of a then clause'],
	['const-pattern', '<input bind:value={c} />', 'a name in the pattern of a const declaration', { options: RUNES, setup: 'const { a: [c] } = { a: [1] };' }],
	['const-typescript', '<input bind:value={(k as any)} />', 'a constant in a type assertion in parentheses', { ts: true }],
	['snippet-parameter-typescript', '{#snippet s(p: any)}<Child bind:x={p!} />{/snippet}', 'a snippet parameter in a non-null assertion', { ts: true, options: RUNES }],
	['props-id-var-this', '<p bind:this={id}></p>', 'the variable of `$props.id()` declared with var, with `bind:this`', { options: RUNES, setup: 'var id = $props.id();' }],
	['let-content', '<Child let:z><input bind:value={z} /></Child>', 'the name of a `let:` directive in the content of the component', { options: LEGACY, lets: true }],
	['let-own', '<Child><p slot="a" let:z bind:this={z}></p></Child>', 'the name of a `let:` directive of the same start tag, with `bind:this`', { options: LEGACY, lets: true }],
	['let-own-component', '<Child><Child slot="a" let:z={{ q }} bind:x={q} /></Child>', 'a name in the pattern of a `let:` directive of the same start tag, on a component with a `slot` attribute', { options: LEGACY, lets: true }],
	['let-own-shadow', '<Child><p slot="a" let:el bind:this={el}></p></Child>', 'the name of a `let:` directive of the same start tag that hides a variable of the script', { options: LEGACY, lets: true }],
	['accepted-names', '{#snippet t()}{/snippet}\n<Child bind:x={t} bind:rest bind:y={d} />', 'the name of a snippet, a rest prop and a derived variable', { options: RUNES, setup: 'let { ...rest } = $props();\nlet d = $derived(1);' }],
	['accepted-runes', '<input bind:value={k.a} />\n<input bind:value={all.x} />\n{#each [o] as item, i}<input bind:value={item.a} /><input bind:value={i.x} />{/each}\n{#snippet s(p)}<input bind:value={p.a} />{#each p as p}<input bind:value={p.b} />{/each}{/snippet}\n<Child bind:x={g} bind:y={A} />\n<input bind:value={() => k, () => all} />', 'members of constants, imports, each items and snippet parameters, names of functions and classes, and a function binding, in runes mode', { options: RUNES, head: "import * as all from 'svelte';\nfunction g() {}\nclass A {}\n" }],
	['accepted-legacy', '{#each [1] as item}<input bind:value={item} />{/each}\n{#each [o] as { a, b: [c] }}<input bind:value={a} /><Child bind:c />{/each}\n{#if v}{@const c = k}<input bind:value={c.a} />{/if}', 'each items in legacy mode', { options: LEGACY }]
]))
	add('assignment', name, markup, what, o);

// ---- bind.early.group-function -----------------------------------------------------------------
add('group-function', 'input', `<input type="checkbox" value="a" bind:group={${GET}} />`, 'a function binding of `bind:group`');
add('group-function', 'component', `<Child bind:group={${GET}} />`, 'a function binding of `bind:group` on a component');
add('group-function', 'accepted', `<input type="radio" value="a" bind:group={v} />\n<input type="radio" value="a" bind:group={o.a} />\n<Child bind:Group={${GET}} bind:group={(o.b).c} />`, 'identifiers and member expressions with `bind:group`, and a function binding of `bind:Group`');

// ---- bind.early.group-snippet ------------------------------------------------------------------
for (const [name, markup, what, options] of /** @type {Array<[string, string, string, any]>} */ ([
	['input', '{#snippet s(p)}<input type="radio" value="a" bind:group={p.a} />{/snippet}', 'a member of a snippet parameter', RUNES],
	['component-legacy', '{#snippet s(x, { q: [p] })}<Child bind:group={(p.a)[x].b} />{/snippet}', 'a member of a destructured snippet parameter, on a component in legacy mode', LEGACY],
	['nested', '{#snippet s(p)}{#each [1] as x}{#snippet t(q)}{#if q}<input type="radio" value="a" bind:group={p[x]} />{/if}{/snippet}{/each}{/snippet}', 'a member of the parameter of an outer snippet in nested blocks', RUNES],
	['accepted', '{#snippet s(p)}\n\t{#each p as p}<input type="radio" value="a" bind:group={p.a} />{/each}\n\t{#if p}{@const q = p}<input type="radio" value="a" bind:group={q.a} />{/if}\n\t<input type="radio" value="a" bind:group={o[p]} />\n\t<input bind:value={p.a} />\n{/snippet}', 'names that shadow or copy a snippet parameter, the parameter in a computed key, and a member of it with another binding name', RUNES]
]))
	add('group-snippet', name, markup, what, { options });
add('group-snippet', 'typescript', '{#snippet s(p: any)}<Child bind:group={((p as any).a)!} />{/snippet}', 'a member of a snippet parameter in type assertions', { options: RUNES, ts: true });
add('group-snippet', 'accepted-let', '{#snippet s(p)}<Child><Child slot="a" let:p bind:group={p.a} /></Child>{/snippet}', 'a name of a `let:` directive of the same start tag that hides a snippet parameter', { options: LEGACY, lets: true });

// ---- bind.early.await --------------------------------------------------------------------------
for (const [name, markup, what, options] of /** @type {Array<[string, string, string, any]>} */ ([
	['getter', '<input bind:value={async () => await f(v), (x) => (v = x)} />', 'an await in the body of an arrow-function getter', ASYNC],
	['setter', '<Child bind:x={() => v, async (x) => { if (x) { v = await f(x); } }} />', 'an await in a block of the body of an arrow-function setter, on a component', ASYNC],
	['operand', '<p bind:this={() => el, await f((x) => (el = x))}></p>', 'an await in an operand that is no function', ASYNC],
	['member', '<input bind:value={o[await f("a")]} />', 'an await in a computed key', ASYNC],
	['parens-setter', '<Child bind:x={() => v, (async (x) => { await f(x); })} />', 'an await in an arrow-function setter in parentheses', ASYNC],
	['mixed-operands', '<Child bind:x={async function () { return await f(v); }, async (x) => (v = await f(x))} />', 'an await in an arrow-function setter behind a function expression', ASYNC],
	['option-off-operand', '<p bind:this={() => el, await f((x) => (el = x))}></p>', 'an await in an operand that is no function, without the option', {}],
	['option-off', '<input bind:value={() => v, async (x) => (v = await f(x))} />', 'an await in an arrow-function setter without the option', {}],
	['option-false', '<input bind:value={o[await f("a")]} />', 'an await in a computed key with the option false', { experimental: { async: false } }]
]))
	add('await', name, markup, what, { options });
const FUNCTIONS =
	'<input bind:value={async function () { return await f(v); }, async function (x) { v = await f(x); }} />\n' +
	'<input bind:value={() => v, (x) => { const g = async () => { v = await f(x); }; g(); }} />\n' +
	'<Child bind:x={() => v, (x) => { ({ async m() { v = await f(x); } }).m(); }} />\n' +
	'<input bind:value={o[(async () => await f(v))]} />';
add('await', 'accepted-functions', FUNCTIONS, 'awaits in function expressions and in nested functions, with the option', { options: ASYNC });
add('await', 'accepted-functions-option-off', FUNCTIONS, 'awaits in function expressions and in nested functions, without the option');

// ---- the model ---------------------------------------------------------------------------------

/** @param {any} v @param {any[]} [out] @returns {any[]} */
function jsFragments(v, out = []) {
	if (Array.isArray(v)) v.forEach((x) => jsFragments(x, out));
	else if (v && typeof v === 'object') {
		if (typeof v.kind === 'string' && v.span && typeof v.text === 'string') out.push(v);
		else Object.values(v).forEach((x) => jsFragments(x, out));
	}
	return out;
}

/** The text without comments. @param {string} s */
const uncomment = (s) => s.replace(/\/\*[^]*?\*\/|\/\/[^\n]*/g, '');

/**
 * The answers for the fragments of the model's abstract syntax. An entry of convert.js for the same
 * expression without the comments and parentheses around it answers for the fragment with them; if
 * there is a parenthesis, the shape is that of a parenthesized expression.
 * @param {any} component @param {any[]} entries @param {string[]} chars @param {boolean} shapes
 */
function rekey(component, entries, chars, shapes) {
	const key = (/** @type {any} */ e) => `${e.kind}:${e.span.start}:${e.span.stop}`;
	const have = new Set(entries.map(key));
	const extra = [];
	for (const f of jsFragments(component)) {
		if (have.has(key(f))) continue;
		const pre = (/** @type {any} */ e) => uncomment(chars.slice(f.span.start, e.span.start).join(''));
		const best = entries
			.filter(
				(e) =>
					e.kind === f.kind &&
					e.span.start >= f.span.start &&
					e.span.stop <= f.span.stop &&
					/^[\s(]*$/.test(pre(e)) &&
					/^[\s)]*$/.test(uncomment(chars.slice(e.span.stop, f.span.stop).join('')))
			)
			.sort((a, b) => b.span.stop - b.span.start - (a.span.stop - a.span.start))[0];
		if (!best) continue;
		const inner = { kind: best.kind, span: best.span, text: chars.slice(best.span.start, best.span.stop).join('') };
		extra.push({ ...best, span: f.span, ...(shapes && pre(best).includes('(') ? { shape: { paren: { expr: inner } } } : {}) });
	}
	return [...entries, ...extra];
}

const FILENAME = 'main.svelte';
const masked = cases.map((c) => {
	if (!c.mask) return c.source;
	const at = c.source.lastIndexOf(c.mask[0]);
	if (at < 0 || c.mask[0].length !== c.mask[1].length) throw new Error(`${c.name}: mask`);
	return c.source.slice(0, at) + c.mask[1] + c.source.slice(at + c.mask[0].length);
});
const convs = cases.map((c, k) => convert(masked[k], c.options));
const items = cases.map((c, k) => {
	const fragments = convs[k].syntax.fragments;
	return { ...astItem(c.source, { fragments }), declarations: declarations(masked[k], astItem(masked[k], { fragments })) };
});
const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
const inputs = cases.map((c, k) => {
	const ast = asts[k];
	if (!ast.ok) throw new Error(`${c.name}: the model does not parse the source text: ${JSON.stringify(ast)}`);
	const base = convs[k];
	const component = ast.component;
	const chars = [...c.source];
	const sheets = component.styles.map((/** @type {any} */ s) => s.sheet);
	const input = codesInput(
		{
			...base,
			component,
			syntax: { ...base.syntax, fragments: rekey(component, base.syntax.fragments, chars, true) },
			static: { ...base.static, bound: rekey(component, base.static.bound, chars, false) }
		},
		masked[k],
		c.options,
		{ filename: FILENAME, warnings: [] }
	);
	input.component.styles.forEach((/** @type {any} */ s, /** @type {number} */ i) => (s.sheet = sheets[i]));
	return { ...input, es: extInput(input, masked[k]).es, side: sideTable(masked[k]) };
});
const outs = run('pkg-08-async-01', inputs);
const letsOuts = run('check-lets', inputs);
/** @param {any} r @returns {string[]} */
const errorCodes = (r) => [...new Set(r.diagnostics.filter((/** @type {any} */ d) => d.severity === 'error').map((/** @type {any} */ d) => d.code))].sort();

// ---- the tests ---------------------------------------------------------------------------------

const CHILD = `<script>\n\tlet { x = $bindable(), ...rest } = $props();\n</script>\n\n<p>{typeof x} {Object.keys(rest).length}</p>\n`;
/** The requirements of the rule that an accepted component of another requirement names, or of the code. */
const SCOPE = /** @type {Record<string, string>} */ ({
	constant_binding: 'scope.assign.binding-const',
	each_item_invalid_assignment: 'scope.assign.each-item',
	snippet_parameter_assignment: 'scope.assign.snippet-param',
	constant_assignment: 'scope.assign.props-id',
	illegal_await_expression: 'async.enable.illegal-directive',
	experimental_async: 'async.enable.required-template'
});

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const r = outs[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	const lets = letsOuts[k];
	if (lets.error) throw new Error(`${c.name}: ${lets.error}`);
	// `check-lets` has no rules for `await`
	if (!c.lets && !/\bawait\b/.test(c.source) && `${errorCodes(r)}` !== `${errorCodes(lets)}`) throw new Error(`${c.name}: the commands differ: ${errorCodes(r)} and ${errorCodes(lets)}`);
	const errors = errorCodes(c.lets ? lets : r).filter((e) => e !== c.also);
	if (errors.length > 1) throw new Error(`${c.name}: several codes: ${errors}`);
	const code = errors[0];
	if (c.name.includes('--accepted') === !!code) throw new Error(`${c.name}: ${code ?? 'no error'}`);
	stats[code ?? 'compile'] = (stats[code ?? 'compile'] ?? 0) + 1;
	const spec = [c.req, ...(code in SCOPE ? [SCOPE[code]] : [])];
	const lines = [`\tspec: ${JSON.stringify(spec)}`, `\tdescription: ${JSON.stringify(`${c.what[0].toUpperCase()}${c.what.slice(1)} (generated from the Lean model)`)}`, `\tkind: '${code ? 'compile-error' : 'compile'}'`];
	if (Object.keys(c.options).length) lines.push(`\tcompileOptions: ${JSON.stringify(c.options)}`);
	if (code) lines.push(`\terror: { code: '${code}' }`);
	files.set(`${c.name}/main.svelte`, c.source);
	if (c.source.includes('./Child.svelte')) files.set(`${c.name}/Child.svelte`, CHILD);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/11-bindings-02.js from the Lean model of the static semantics\n` +
			`// (formal/lean/SvelteStatic/Pkg11Bindings02Rules.lean, Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n${lines.join(',\n')}\n});\n`
	);
});

// ---- the files ---------------------------------------------------------------------------------
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');
if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: cases.length, ...stats }, null, 1));
}
