#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-10-template-tags-08) for snippets as JavaScript
 * values, for changes of the callee of a render tag and for the destruction of rendered snippets, from the
 * Lean model `svelte-model snippet-values` (formal/lean/SvelteRender/Pkg10TemplateTags08*.lean), whose
 * definitions the theorems of the package are about.
 *
 * Every expected value is one of the model: the HTML after the mount and after each click, for each click
 * which elements of the document are elements that existed before it (`kept`: their former positions, -1
 * for a new element), the runs (`+v`) and teardowns (`-v`) of the attachments in each step (sorted: their
 * order is not a subject of the package), the server output, and the runtime error codes. For an exception
 * whose code the specification leaves open, a test checks only that there is one. A program that reaches
 * implementation-defined behavior is refused.
 *
 * In a test of the form `kinds`, each component is mounted in an error boundary of its own.
 *
 * The abstract syntax of the components is that of `svelte/compiler` `parse`: only the parser is taken from
 * the reference.
 *
 *   node tools/lean-packages/10-template-tags-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parse } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const KEY = '90-formal-pkg-10-template-tags-08';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const check = process.argv.includes('--check');
const q = (/** @type {any} */ v) => JSON.stringify(v);

/**
 * @typedef {{ script?: string, template: string }} Comp
 * @typedef {{ name: string, spec: string[], description: string, dev?: boolean, legacy?: boolean, client?: boolean,
 *   clicks?: number[] }} Common
 * @typedef {Common & { files: Record<string, Comp> }} Case `main` is mounted; `client`: only the client modes
 * @typedef {Common & { kinds: Record<string, Comp> }} Kinds
 */

/** The spec ids of the package. */
const S = {
	change: 'render.callee-change',
	optional: 'render.optional',
	nullish: 'render.nullish',
	destroy: 'snippet.destroy',
	func: 'snippet.value.function',
	identity: 'snippet.value.identity',
	call: 'snippet.value.direct-call',
	string: 'snippet.value.stringify',
	exports: 'snippet.export.instance',
	invalid: 'snippet.props.invalid-default'
};
/** @param {string} s @param {string} [label] */
const button = (s, label = 'x') => `<button onclick={() => { ${s} }}>${label}</button>`;
/** @param {string} e */
const probe = (e) => `{@attach probe(${e})}`;
/** An `attempt` for each expression. @param {string[]} es */
const attempts = (...es) => es.map((e) => `<i>{attempt(() => ${e})}</i>`).join('');

/** Values that the modules of the tests export, as expressions. */
const VALUES = { none: 'null' };
const LIB = `/** The value of a function, or the code of its exception, or 'threw' for an exception without a code. */
export function attempt(f) {
	try {
		return f();
	} catch (e) {
		return code(e) ?? 'threw';
	}
}

/** The runtime error code of an exception. */
export function code(e) {
	return /^[a-z]+(_[a-z]+)+(?=\\n|$)/.exec(e?.message ?? '')?.[0];
}

/** An attachment that logs its runs and teardowns. */
export const probe = (v) => () => {
	console.log('+' + v);
	return () => console.log('-' + v);
};

export let none = null;
`;

const AB = `{#snippet a(n)}<i ${probe(`'a' + n`)}>a{n}</i>{/snippet}{#snippet b(n)}<b ${probe(`'b' + n`)}>b{n}</b><u>{n}</u>{/snippet}`;

/** @type {(Case | Kinds)[]} */
const cases = [
	// ---- the callee of a render tag changes ----
	{
		name: 'callee-change', spec: [S.change, S.destroy],
		description: 'a callee that evaluates to another snippet replaces the content at the place of the tag, and with the same snippet the content is kept and only its arguments change',
		files: {
			main: {
				script: 'let f = $state(0); let n = $state(1);',
				template: `${AB}<p>[{@render (f % 2 ? b : a)(n)}]</p><s>{n}</s>${button('f += 1')}${button('n += 1')}${button('f += 2')}${button('f += 1; n += 1')}`
			}
		},
		clicks: [0, 1, 2, 3, 0]
	},
	{
		name: 'callee-value', spec: [S.change, S.identity],
		description: 'the callee is a snippet value in state: assigning the same snippet, directly or in a new object, keeps the DOM nodes, the effects and the state of the body, and going back to a snippet creates a new instance',
		files: {
			main: {
				script: 'let o = $state({ f: undefined });',
				template: `{#snippet a(p)}{let x = $state(0)}<i ${probe('p')}>{p}{x}</i>${button('x += 1')}{/snippet}{#snippet b(p)}<b ${probe(`p + 'b'`)}>{p}</b>{/snippet}
{#if o.f}{@render o.f('p')}{/if}${button('o = { f: a }', 'a')}${button('o = { f: b }', 'b')}`
			}
		},
		clicks: [0, 0, 1, 2, 1, 0]
	},
	{
		name: 'callee-nested', spec: [S.change, S.destroy],
		description: 'the replaced snippet renders another one, in a block and in a component: everything in it is destroyed, and content outside of it is kept',
		files: {
			main: {
				script: `import Box from './Box.svelte'; let f = $state(true);`,
				template: `{#snippet leaf(n)}<i ${probe('n')}>{n}</i>{/snippet}{#snippet a()}{#each [1, 2] as n}{@render leaf(n)}{/each}<Box>{@render leaf(3)}</Box>{/snippet}{#snippet b()}{@render leaf(4)}{/snippet}
<div>{@render leaf(0)}{@render (f ? a : b)()}{@render leaf(5)}</div>${button('f = !f')}`
			},
			Box: { script: 'let { children } = $props();', template: `<p ${probe(`'box'`)}>{@render children()}</p>` }
		},
		clicks: [0, 0]
	},
	// ---- optional render tags ----
	{
		name: 'optional', spec: [S.optional, S.destroy, S.change],
		description: 'an optional render tag renders nothing for undefined and null, renders the snippet when there is one, replaces it, and removes it when the callee is nullish again',
		files: {
			main: {
				script: 'let s = $state(undefined); let n = $state(1);',
				template: `${AB}<p>[{@render s?.(n)}]</p>${button('s = a')}${button('s = null')}${button('s = b')}${button('s = undefined')}${button('n += 1')}`
			}
		},
		clicks: [1, 0, 4, 2, 1, 4, 0, 3]
	},
	{
		name: 'optional-values', spec: [S.optional], dev: true,
		description: 'in development mode, optional render tags with nullish variables, props, members, parameters and call results of every kind render nothing, also on the server',
		files: {
			main: {
				script: `import C from './C.svelte'; import { none } from './lib.js'; let s = $state(null); const plain = null; let o = $state({ f: { g: undefined } });`,
				template: `{#snippet p(x)}({@render x?.(1)}){/snippet}{#snippet t(n)}<i>{n}</i>{/snippet}{@render s?.()}{@render plain?.()}{@render none?.()}{@render o.f.g?.()}{@render o?.h?.()}{@render undefined?.()}{@render null?.()}{@render p()}{@render p(null)}{@render p(t)}
<C /><C f={null} /><C f={t}>c</C>{#each [null, t] as e}{@const k = e}<b>{@render e?.(2)}{@render k?.(3)}</b>{/each}`
			},
			C: { script: 'let { f, children } = $props();', template: '<p>{@render f?.(4)}{@render children?.()}</p>' }
		}
	},
	{
		name: 'optional-chain', spec: [S.optional, S.change], dev: true,
		description: 'in development mode a render tag whose expression is an optional chain is optional wherever its ?. is: it renders nothing when a link of the chain or the callee is nullish, renders the snippet when there is one, and removes it again',
		files: {
			main: {
				script: 'let o = $state(undefined); let q = $state({ g: null });',
				template: `${AB}<p>{@render o?.f(1)}</p><p>{@render o?.e.g(2)}</p><p>{@render q.g?.f(3)}</p><p>{@render (o?.h)?.(4)}</p>${button('o = { f: a, e: { g: b }, h: b }; q = { g: { f: a } }')}${button('o = { f: b, e: {} }; q = { g: {} }')}${button('o = null; q = {}')}`
			}
		},
		clicks: [0, 1, 0, 2, 1]
	},
	// ---- the render tag is removed ----
	{
		name: 'destroy-blocks', spec: [S.destroy],
		description: 'a render tag that is removed with an if block, an else branch or an item of an each block destroys the instance of the body: its elements, and its effects with one teardown each',
		files: {
			main: {
				script: 'let on = $state(true); let l = $state([1, 2, 3]);',
				template: `{#snippet s(n)}<i ${probe('n')}><b ${probe(`n + 'b'`)}>{n}</b></i>{#if on}<u ${probe(`n + 'u'`)}>u</u>{/if}{/snippet}
{#if on}<p>{@render s('if')}</p>{:else}{@render s('else')}{/if}{#each l as n}{@render s(n)}{/each}${button('on = !on')}${button('l = [4]')}${button('l = []')}`
			}
		},
		clicks: [0, 1, 0, 2]
	},
	{
		name: 'destroy-tag-in-snippet', spec: [S.destroy],
		description: 'a render tag that is removed because the snippet or the component that contains it is no longer rendered destroys the instance of the body, also when the block of the snippet is elsewhere',
		files: {
			main: {
				script: `import C from './C.svelte'; let on = $state(true); let n = $state(1);`,
				template: `{#snippet leaf(k)}<i ${probe('k + n')}>{k}{n}</i>{/snippet}{#snippet outer()}<p>{@render leaf('o')}</p>{/snippet}
{@render (on ? outer : null)?.()}{#if on}<C s={leaf} />{/if}{@render leaf('m')}${button('on = !on')}${button('n += 1')}`
			},
			C: { script: 'let { s } = $props();', template: `<div>{@render s('c')}</div>` }
		},
		clicks: [1, 0, 1, 0, 0]
	},
	// ---- nullish callees ----
	{
		name: 'nullish-reactive', spec: [S.nullish], dev: true, client: true,
		description: 'in development mode a render tag that is not optional and has a nullish callee throws invalid_snippet when the callee is a member expression, a global, a prop, a state or derived variable, an each item, a const tag, a parameter of a snippet, or another expression',
		kinds: {
			Member: { script: 'const o = { f: null };', template: '<p>{@render o.f()}</p>' },
			MemberOfSnippet: { script: 'const o = {};', template: '{#snippet f()}x{/snippet}{@render o.f(f)}' },
			Global: { template: '{@render undefined()}' },
			Prop: { script: 'let { f } = $props();', template: '{@render f()}' },
			PropDefault: { script: 'let { f = null } = $props();', template: '{@render f()}' },
			State: { script: 'let f = $state();', template: '{@render f()}' },
			Derived: { script: 'let o = $state({}); let f = $derived(o.f);', template: '{@render f()}' },
			Item: { template: '{#each [null] as f}{@render f()}{/each}' },
			Const: { template: '{#if true}{@const f = null}{@render f()}{/if}' },
			Parameter: { template: '{#snippet s(f)}<b>{@render f()}</b>{/snippet}{@render s()}' },
			TagState: { template: '{#if true}{let f = $state(null)}{@render f()}{/if}' },
			TagDerived: { template: '{#if true}{const f = $derived(null)}{@render f()}{/if}' },
			Conditional: { script: 'const f = null;', template: '{@render (true ? f : null)()}' },
			ChainInParentheses: { script: 'let o = $state(null);', template: '<p>{@render (o?.f)()}</p>' },
			ChainInArgument: { script: 'let o = $state({});', template: '<p>{@render o.f(o?.g)}</p>' },
			Shadowed: { script: 'const f = null;', template: '{#each [null] as f}{@render f()}{/each}' }
		}
	},
	{
		name: 'nullish-ordinary', spec: [S.nullish], dev: true, client: true,
		description: 'in development mode a render tag that is not optional and whose nullish callee is an identifier that denotes a non-reactive binding throws',
		kinds: {
			Let: { script: 'let f = null;', template: '{@render f()}' },
			ConstUndefined: { script: 'const f = undefined;', template: '<p>{@render f()}</p>' },
			Import: { script: `import { none } from './lib.js';`, template: '{@render none()}' },
			FunctionDeclaration: { script: 'function f() {} f = null;', template: '{@render f()}' },
			ClassDeclaration: { script: 'class A {} A = null;', template: '{@render A()}' },
			Parentheses: { script: 'const f = null;', template: '{@render (f)()}' },
			TagConst: { template: '{#if true}{const f = null}{@render f()}{/if}' }
		}
	},
	{
		name: 'nullish-legacy', spec: [S.nullish], dev: true, client: true, legacy: true,
		description: 'in legacy mode a nullish callee that is a prop, a variable that a reactive statement declares or a legacy state variable throws invalid_snippet, and another variable of the script throws',
		kinds: {
			Prop: { script: 'export let f = null;', template: '{@render f()}' },
			PropSpecifier: { script: 'export let f = undefined;', template: '{#if true}{@render f()}{/if}' },
			Implicit: { script: '$: f = null;', template: '{@render f()}' },
			Updated: { script: 'let f = null;', template: `{@render f()}${button('f = 1')}` },
			NotUpdated: { script: 'let f = null;', template: '{@render f()}' },
			OtherUpdated: { script: 'let f = null; let g = null;', template: `{@render g()}${button('f = 1')}` }
		}
	},
	{
		name: 'nullish-mount', spec: [S.nullish], dev: true, client: true,
		description: 'in development mode the mount of a component with a render tag whose callee is a member with the value undefined fails with invalid_snippet',
		files: { main: { script: 'let o = $state({});', template: '<p>{@render o.f(1)}</p>' } }
	},
	{
		name: 'nullish-update', spec: [S.nullish], dev: true, client: true,
		description: 'in development mode an update after which the callee of a render tag is null fails with invalid_snippet',
		files: { main: { script: 'let f = $state();', template: `{#snippet a()}<i>a</i>{/snippet}{#if f !== undefined}{@render f()}{/if}${button('f = a')}${button('f = null')}` } },
		clicks: [0, 1]
	},
	// ---- snippets as values ----
	...[false, true].map((dev) => ({
		name: dev ? 'values-dev' : 'values', spec: [S.func, S.identity], dev,
		description: `${dev ? 'in development mode ' : ''}typeof is "function" for snippets as names, props, children, parameters, members and items, and every read of a name in one instance of its fragment gives the same value, also after updates`,
		files: {
			main: {
				script: `import C from './C.svelte'; let n = $state(0); let old = $state(null); let inner = $state(null);`,
				template: `{#snippet a()}{n}{/snippet}{#snippet b(f)}<s>{typeof(f)} {f === a} {f === b}</s>{/snippet}
<p>{typeof(a)} {typeof(b)} {typeof(old)} {typeof(n)} {a === a} {a === b} {old === a} {n}</p>{@render b(a)}{@render b(b)}{@render b(1)}
{#each [a, b] as f, i}{#snippet c()}{i}{/snippet}<b>{typeof(f)} {f === a} {typeof(c)} {inner === c} {c === c}</b>${button('inner = c', 'inner')}{/each}<C f={a} g={a}>t{#snippet d()}{/snippet}</C>${button('old = a; n += 1', 'old')}`
			},
			C: {
				script: 'let { f, g, d, children, missing } = $props(); let o = $state({ f: 0 });',
				template: `<u>{typeof(f)} {f === g} {f === d} {typeof(d)} {typeof(children)} {typeof(missing)} {typeof(o.f)} {o.f === f}</u>${button('o = { f: g }', 'o')}`
			}
		},
		clicks: [0, 3, 2, 1, 3]
	})),
	{
		name: 'direct-call', spec: [S.call], dev: true,
		description: 'in development mode a call of a snippet without arguments or with values that are no DOM node throws invalid_snippet_arguments, on the client and on the server, for the name of a snippet, a prop, an element of an array and a parameter',
		files: {
			main: {
				script: `import C from './C.svelte'; let o = $state({}); let r = $state('');`,
				template: `{#snippet a(x)}<i>{x}</i>{/snippet}{#snippet b(f)}${attempts('f()', 'f(f)')}{/snippet}
<p>${attempts('a()', 'a(1)', `a('x', 2)`, 'a(a)', 'a(undefined)', 'a({ x: 1 })', '[a][0]()', '(o.f || a)(null)')}</p>{@render b(a)}<C {a}>x</C>{r}${button('r = attempt(() => a())', 'call')}{@render a(3)}`
			},
			C: { script: 'let { a, children } = $props();', template: `<u>${attempts('a()', 'a(children)')}</u>` }
		},
		clicks: [0]
	},
	{
		name: 'direct-call-children', spec: [S.call], dev: true,
		description: 'in development mode a call of the children snippet of the content of a component element without arguments throws invalid_snippet_arguments, on the client and on the server',
		files: {
			main: { script: `import C from './C.svelte';`, template: '<C>x</C>' },
			C: { script: 'let { children } = $props();', template: `<p>${attempts('children()', 'children(0)')}</p>` }
		}
	},
	{
		name: 'direct-call-node', spec: [S.call], dev: true, client: true,
		description: 'in development mode on the client a call of a snippet whose first argument is a DOM node throws invalid_snippet_arguments when a further argument is no function',
		files: {
			main: {
				template: `{#snippet a(x)}<i>{x}</i>{/snippet}<p>${attempts('a(document.body, 1)', 'a(document.body, a, null)', 'a(document.body, undefined)', 'a(1, a)')}</p>`
			}
		}
	},
	{
		name: 'stringify', spec: [S.string], dev: true,
		description: 'in development mode every conversion of a snippet to a string throws snippet_without_render_tag, on the client and on the server: String(), concatenation, arithmetic, relational operators, property keys and elements of arrays',
		files: {
			main: {
				script: `import C from './C.svelte'; let o = $state({ x: 1 }); let r = $state('');`,
				template: `{#snippet a(x)}<i>{x}</i>{/snippet}{#snippet b(f)}${attempts('String(f)')}{/snippet}
<p>${attempts('String(a)', `'' + a`, `a + ''`, 'a + 1', '-a', 'a * 2', 'a < 1', 'o[a]', 'String([a])', `[1, [null, a]] + ''`, 'a === 1', 'String([1, null])')}</p>{@render b(a)}<C {a}>x</C>{r}${button(`r = attempt(() => 'x' + a)`, 'call')}`
			},
			C: { script: 'let { a, children } = $props();', template: `<u>${attempts('String(a)', 'String(children)')}</u>` }
		},
		clicks: [0]
	},
	{
		name: 'stringify-expression', spec: [S.string], dev: true,
		description: 'in development mode an expression tag with a snippet throws snippet_without_render_tag, on the client and on the server',
		files: { main: { template: `{#snippet a()}x{/snippet}<p>{a}</p>` } }
	},
	{
		name: 'stringify-text', spec: [S.string], dev: true,
		description: 'in development mode an expression tag with a snippet between text and other expression tags throws snippet_without_render_tag, on the client and on the server',
		files: { main: { script: 'let n = $state(1);', template: `{#snippet a()}x{/snippet}<p>{n} is {n === 1 ? a : n}!</p>` } }
	},
	{
		name: 'stringify-children', spec: [S.string], dev: true,
		description: 'in development mode an expression tag with children, in an array, throws snippet_without_render_tag, on the client and on the server',
		files: {
			main: { script: `import C from './C.svelte';`, template: '<C>x</C>' },
			C: { script: 'let { children } = $props();', template: '<p>{[1, children]}</p>' }
		}
	},
	// ---- snippets as instance exports ----
	{
		name: 'export', spec: [S.exports, S.func, S.identity], client: true,
		description: 'top-level snippets that the instance script exports, with and without references to the instance and with another name, are properties of the instance exports, and another component renders them with the state of the instance that exports them',
		files: {
			main: {
				script: `import C from './C.svelte'; let r = $state(); let s = $state(); let n = $state(1);`,
				template: `<C id="r" bind:this={r} /><C id="s" bind:this={s} /><p>{@render r?.uses?.(n)}</p><p>{@render s?.uses?.(n)}</p>{#if r}{@render r.plain(n)}{@render r.renamed()}<b>{typeof(r.uses)} {typeof(r.local)} {r.uses === r.uses} {r.uses === r.renamed} {r.uses === s?.uses}</b>{/if}${button('n += 1')}`
			},
			C: {
				script: 'let { id } = $props(); let k = $state(0); export { uses, plain, local as renamed };',
				template: `{#snippet uses(x)}<i ${probe('id + x')}>{id}{k}{x}</i>${button('k += 10')}{/snippet}{#snippet plain(x)}<u>{x}</u>{/snippet}{#snippet local()}<s>{id}{@render plain(id)}</s>{/snippet}{@render uses('own')}`
			}
		},
		clicks: [0, 3, 2, 4]
	},
	{
		name: 'export-destroyed', spec: [S.exports, S.optional, S.destroy], client: true,
		description: 'a snippet that an instance exports is rendered by its parent while the instance exists, and is a new snippet of the new instance after the component is created again',
		files: {
			main: {
				script: `import C from './C.svelte'; let r = $state(); let on = $state(false);`,
				template: `<p>{@render r?.f?.('m')}</p>{#if on}<C bind:this={r} />{/if}${button('on = !on', 'on')}`
			},
			C: {
				script: 'let k = $state(0); export { f };',
				template: `{#snippet f(x)}<i ${probe('x')}>{x}{k}</i>{/snippet}${button('k += 1', 'k')}`
			}
		},
		clicks: [0, 0, 0]
	},
	// ---- children with a let: directive ----
	{
		name: 'let-children', spec: [S.invalid], dev: true,
		description: 'the children prop of a component with a let: directive and content is a function that throws invalid_default_snippet when it is called or rendered, and an explicit children snippet or no let: directive gives a snippet',
		files: {
			main: {
				script: `import C from './C.svelte';`,
				template: `<C let:x>text</C><C let:x={y}><i>{y}</i></C><C show>plain</C><C show>{#snippet children()}<b>snippet</b>{/snippet}</C>`
			},
			C: {
				script: `let { children, show } = $props();`,
				template: `<p>{typeof(children)}{#if show}{@render children()}{:else}<i>{attempt(() => children())}</i>{/if}</p>`
			}
		}
	},
	...[
		{ name: 'let-children-render', dev: true, tag: '{@render children()}', what: 'in development mode a render tag' },
		{ name: 'let-children-optional', dev: false, tag: '<b>{@render children?.()}</b>', what: 'an optional render tag' }
	].map(({ name, dev, tag, what }) => ({
		name, spec: [S.invalid], dev,
		description: `${what} with the children prop of a component with a let: directive throws invalid_default_snippet, on the client and on the server`,
		files: {
			main: { script: `import C from './C.svelte';`, template: '<C let:x><i>{x}</i></C>' },
			C: { script: 'let { children } = $props();', template: tag }
		}
	}))
];

// ---- the sources ---------------------------------------------------------------------------------
/** @param {Comp} c */
function sourceOf(c) {
	const used = ['attempt', 'probe'].filter((n) => c.template.includes(`${n}(`));
	const lines = (c.script ?? '').split(/(?<=;) (?=let |const |export |import |function |class |\$:)/).filter(Boolean);
	if (used.length) lines.unshift(`import { ${used.join(', ')} } from './lib.js';`);
	return `${lines.length ? `<script>\n${lines.map((l) => `\t${l}\n`).join('')}</script>\n\n` : ''}${c.template}\n`;
}

/** The code point offset of a UTF-16 offset. @param {string} text @param {number} at */
const cp = (text, at) => Array.from(text.slice(0, at)).length;

/** The spans of the names that declaration tags declare with a rune that makes them reactive. @param {string} text */
function reactiveTags(text) {
	/** @type {any[]} */
	const out = [];
	/** @param {any} x */
	const visit = (x) => {
		if (Array.isArray(x)) return x.forEach(visit);
		if (!x || typeof x !== 'object') return;
		if (x.type === 'DeclarationTag')
			for (const d of x.declaration.declarations)
				if (/^\$(state|state\.raw|derived|derived\.by)\(/.test(d.init ? text.slice(d.init.start, d.init.end) : ''))
					out.push({ start: cp(text, d.id.start), stop: cp(text, d.id.end) });
		Object.values(x).forEach(visit);
	};
	visit(parse(text, { modern: true }).fragment);
	return out;
}

/** @param {string} name @param {Comp} c @param {Common} t */
function component(name, c, t) {
	const text = sourceOf(c);
	const options = { filename: `${name}.svelte`, runes: !t.legacy, ...(t.dev ? { dev: true } : {}) };
	return { name, ...convert(text, { runes: !t.legacy }), reactive: t.legacy ? [] : reactiveTags(text), values: Object.entries(VALUES), filename: options.filename };
}

// ---- the model -----------------------------------------------------------------------------------
/** One program for each case, and one for each component of a case of the form `kinds`. */
const inputs = cases.flatMap((t) =>
	'kinds' in t
		? Object.entries(t.kinds).map(([name, c]) => ({ components: [component(name, c, t)], dev: !!t.dev, clicks: [] }))
		: [{ components: Object.entries(t.files).map(([name, c]) => component(name, c, t)), dev: !!t.dev, clicks: t.clicks ?? [] }]
);
/** @type {any[]} */
const outs = JSON.parse(execFileSync(BIN, ['snippet-values'], { input: JSON.stringify(inputs), encoding: 'utf8', maxBuffer: 1 << 28 }));

// ---- the tests -----------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
let at = 0;
for (const t of cases) {
	/** @param {string} why @returns {never} */
	const fail = (why) => { throw new Error(`${t.name}: ${why}`); };
	const names = Object.keys('kinds' in t ? t.kinds : t.files);
	/** @type {any[]} */
	const results = outs.slice(at, (at += 'kinds' in t ? names.length : 1));
	results.forEach((r) => { if (r.error) fail(r.error); });
	const comps = Object.entries('kinds' in t ? t.kinds : t.files);
	for (const [name, c] of comps) files.set(`${t.name}/${name}.svelte`, sourceOf(c));
	files.set(`${t.name}/lib.js`, LIB);

	/** @type {string[]} */
	const fields = [];
	/** @type {string[]} */
	const body = [];
	let args = '';
	let level = Object.entries('kinds' in t ? {} : t.files).some(([, c]) => c.template.includes('attempt('));
	if (t.client) fields.push(`modes: ['client']`);
	fields.push(`compileOptions: ${q({ runes: !t.legacy, ...(t.dev ? { dev: true } : {}) })}`);

	/** An exception of the model: its code, or null when the code is not specified. @param {any} s */
	const codeOf = (s) => {
		if (s.error === 'implementation-defined' || s.error.startsWith('model: ')) fail(s.error);
		return s.code ? s.error : null;
	};

	if ('kinds' in t) {
		// a boundary around each component shows the code of the exception, or that there was one
		const shown = results.map((r, i) => {
			const s = r.steps[0];
			if (!s.error) fail(`${names[i]} does not throw`);
			return codeOf(s) ?? 'threw';
		});
		level = shown.some((s) => s !== 'threw');
		files.set(
			`${t.name}/main.svelte`,
			`<script>\n${level ? `\timport { code } from './lib.js';\n` : ''}${names.map((n) => `\timport ${n} from './${n}.svelte';\n`).join('')}</script>\n\n` +
				names.map((n, i) => `<svelte:boundary>\n\t<${n} />\n\t{#snippet failed(e)}<p>${n}: ${shown[i] === 'threw' ? 'threw' : '{code(e)}'}</p>{/snippet}\n</svelte:boundary>\n`).join('')
		);
		fields.push(`html: ${q(names.map((n, i) => `<p>${n}: ${shown[i]}</p>`).join(''))}`);
	} else {
		const { server, steps } = results[0];
		const last = steps[steps.length - 1];
		const error = last.error ? codeOf(last) ?? fail(`an exception without a code: ${last.error}`) : null;
		if (!steps[0].error) fields.push(`html: ${q(steps[0].html)}`);
		if (!t.client) {
			if (typeof server === 'string') fields.push(`ssrHtml: ${q(server)}`);
			else if (codeOf(server) !== error) fail(`the server: ${q(server)}`);
			if (error && typeof server === 'string') fail('only the client fails');
		}
		if (error) fields.push(`runtimeError: ${q(error)}`);
		const good = steps.filter((/** @type {any} */ s) => !s.error);
		const logged = good.some((/** @type {any} */ s) => s.log.length);
		if (logged) body.push(`assert.deepEqual(logs.splice(0).sort(), ${q([...steps[0].log].sort())});`);
		if (good.length > 1) {
			body.push(
				`const all = () => [...target.querySelectorAll('*')];`,
				`const click = (n, html, kept${logged ? ', log' : ''}) => {`,
				`\tconst before = all();`,
				`\tflushSync(() => target.querySelectorAll('button')[n].click());`,
				`\tassert.htmlEqual(target.innerHTML, html);`,
				`\tassert.deepEqual(all().map((e) => before.indexOf(e)), kept);`,
				...(logged ? [`\tassert.deepEqual(logs.splice(0).sort(), log);`] : []),
				`};`
			);
		}
		(t.clicks ?? []).forEach((n, i) => {
			const [old, now] = [steps[i], steps[i + 1]];
			if (now.error) return body.push(`flushSync(() => target.querySelectorAll('button')[${n}].click());`);
			const kept = now.ids.map((/** @type {number} */ id) => old.ids.indexOf(id));
			body.push(`click(${n}, ${q(now.html)}, ${q(kept)}${logged ? `, ${q([...now.log].sort())}` : ''});`);
		});
		args = [
			...(good.length > 1 || logged ? ['assert'] : []),
			...(steps.length > 1 ? ['target', 'flushSync'] : []),
			...(logged ? ['logs'] : [])
		].join(', ');
	}
	files.set(
		`${t.name}/test.js`,
		`// Generated by tools/lean-packages/10-template-tags-08.js from the Lean model \`snippet-values\` (Annex D). Do not edit: regenerate.\n` +
			`import { defineTest } from '#harness';\n\nexport default defineTest({\n\tspec: ${q(t.spec)},\n` +
			`\tdescription: ${q(`${t.description[0].toUpperCase()}${t.description.slice(1)} (generated from the Lean model)`)},\n\tkind: 'runtime',\n` +
			(level ? `\tlevel: 'diagnostic',\n` : '') +
			fields.map((f) => `\t${f}`).join(',\n') +
			(body.length ? `,\n\ttest({ ${args} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}` : '') +
			`\n});\n`
	);
	if (![...files].some(([f, x]) => f.startsWith(`${t.name}/`) && x.includes('./lib.js'))) files.delete(`${t.name}/lib.js`);
}

// ---- the files -----------------------------------------------------------------------------------
if (check) {
	const present = new Set(
		fs.existsSync(OUT)
			? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
			: []
	);
	/** @type {string[]} */
	const problems = [];
	for (const [f, text] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${KEY}: ${cases.length} tests`);
}
