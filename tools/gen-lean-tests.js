#!/usr/bin/env node
/**
 * Generator of conformance tests from the Lean model of client rendering (Annex D.6,
 * spec/93-annex-d-formal/06-render.md).
 *
 *   node tools/gen-lean-tests.js [--count N] [--seed S] [--out DIR] [--model "CMD ..."] [--check]
 *
 * It enumerates small programs in the subset that the Lean model `SvelteRender` formalizes, with
 * expressions in the tiny expression language that the model's oracle evaluates
 * (formal/lean/SvelteRender/Tiny.lean): elements, text, expression tags, attributes, `class` and
 * `style` attributes and directives, if/each (keyed and unkeyed)/key/await blocks, snippets and
 * render tags, const and HTML tags, components with props, snippet props and children,
 * `svelte:element` and `svelte:boundary`.
 *
 * For each program it builds the abstract syntax (the JSON form of `SvelteCore.Fragment`) and a
 * list of steps (the values of the state variables), asks the model for the DOM after mounting
 * and after each update (`svelte-model render`, one batch), and writes a test into
 * tests/suite/90-formal-render/<name>/ that mounts the component, clicks a button that assigns the
 * next step's values, and compares the canonical DOM of the `<output>` element with the model's,
 * and the identity of the nodes: an element that the model keeps is the same DOM node, an
 * element that the model creates is a new one, and the text nodes of a kept element whose content
 * is one text run or one HTML tag are kept or replaced as the model keeps or replaces that
 * content (markup.expression-tag.update, html-tag.update).
 *
 * Each test is tagged with one requirement of its family that the program exercises, decided from
 * the values of the steps and the model's output (`reqs` of each family, `chooseReq`).
 *
 * The model also computes the denotational `render` for every step; the generator checks that it
 * agrees with the operational result (Theorem `update_view`), except after a boundary has failed,
 * where the spec's failed state is sticky.
 *
 * Everything is deterministic for a given seed. `--model` defaults to
 * formal/lean/.lake/build/bin/svelte-model (run from formal/lean). `--check` generates into a
 * temporary directory and compares with the existing tests instead of writing them.
 */
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal', 'lean');

const { values: args } = parseArgs({
	options: {
		count: { type: 'string', default: '40' },
		seed: { type: 'string', default: '1' },
		out: { type: 'string', default: path.join(ROOT, 'tests', 'suite', '90-formal-render') },
		model: { type: 'string', default: path.join(LEAN, '.lake', 'build', 'bin', 'svelte-model') },
		check: { type: 'boolean', default: false }
	}
});

const PER_FAMILY = Number(args.count);

// ---------------------------------------------------------------------------------------------
// Deterministic random numbers (mulberry32)

function rng(seed) {
	let a = seed >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (xs) => xs[Math.floor(next() * xs.length)],
		bool: (p = 0.5) => next() < p,
		shuffle: (xs) => {
			const a = xs.slice();
			for (let i = a.length - 1; i > 0; i--) {
				const j = Math.floor(next() * (i + 1));
				[a[i], a[j]] = [a[j], a[i]];
			}
			return a;
		}
	};
}

function hash(s) {
	let h = 2166136261;
	for (const c of s) h = Math.imul(h ^ c.charCodeAt(0), 16777619);
	return h >>> 0;
}

// ---------------------------------------------------------------------------------------------
// Values of the state variables, as source text of the tiny language (and of JavaScript)

const WORDS = ['a', 'b', 'cd', 'x y', 'q'];

function lit(v) {
	if (v === null) return 'null';
	if (typeof v === 'string') return `'${v}'`;
	if (Array.isArray(v)) return `[${v.map(lit).join(', ')}]`;
	if (typeof v === 'object') return `{ ${Object.entries(v).map(([k, x]) => `${k}: ${lit(x)}`).join(', ')} }`;
	return String(v);
}

/** A value of a type. */
function value(r, type) {
	switch (type) {
		case 'int':
			return r.int(0, 9);
		case 'str':
			return r.pick(WORDS);
		case 'bool':
			return r.bool();
		case 'ints':
			return r.shuffle([1, 2, 3, 4, 5, 6]).slice(0, r.int(0, 5));
		case 'objs':
			return r.shuffle([1, 2, 3, 4, 5, 6]).slice(0, r.int(0, 5)).map((id) => ({ id, t: r.pick(WORDS) }));
		case 'obj?':
			return r.bool(0.7) ? { id: r.int(1, 9), t: r.pick(WORDS) } : null;
		case 'tag':
			return r.pick(['div', 'span', 'b', 'section', 'svg', null]);
		default:
			throw new Error(type);
	}
}

/** The state variables every program may use, with their types. */
const VARS = { a: 'int', b: 'int', s: 'str', f: 'bool', xs: 'ints', os: 'objs', o: 'obj?', tag: 'tag' };

// ---------------------------------------------------------------------------------------------
// Expressions of the tiny language, by type

function intExpr(r, scope) {
	const ints = scope.filter((v) => v.type === 'int').map((v) => v.name);
	const opts = [() => r.pick(ints), () => `${r.pick(ints)} + ${r.int(1, 3)}`, () => `${r.pick(ints)} * 2`,
		() => `${r.pick(ints)} % 3`];
	if (scope.some((v) => v.name === 'xs')) opts.push(() => 'xs.length');
	return r.pick(opts)();
}

function strExpr(r, scope) {
	const strs = scope.filter((v) => v.type === 'str').map((v) => v.name);
	const opts = [() => `'${r.pick(['k', 'm n', 'z'])}'`];
	if (strs.length) opts.push(() => r.pick(strs), () => `${r.pick(strs)} + '!'`);
	opts.push(() => `${intExpr(r, scope)} > 4 ? 'big' : 'small'`);
	return r.pick(opts)();
}

function boolExpr(r, scope) {
	const bools = scope.filter((v) => v.type === 'bool').map((v) => v.name);
	const opts = [() => `${intExpr(r, scope)} > ${r.int(2, 6)}`, () => `${intExpr(r, scope)} % 2 === 0`];
	if (bools.length) opts.push(() => r.pick(bools), () => `!${r.pick(bools)}`);
	return r.pick(opts)();
}

function textExpr(r, scope) {
	return r.pick([intExpr, strExpr, boolExpr])(r, scope);
}

// ---------------------------------------------------------------------------------------------
// Programs: an internal tree, printed both as Svelte source and as SvelteCore abstract syntax

const SP = { start: 0, stop: 0 };
const J = (text, kind = 'expression') => ({ kind, span: SP, text });

function avalAst(v) {
	switch (v.t) {
		case 'bool':
			return 'boolean';
		case 'str':
			return { chunks: { quote: 'double', chunks: [{ text: { raw: v.s, data: v.s, span: SP } }] } };
		case 'expr':
			return { expression: { expr: J(v.e), shorthand: false, span: SP } };
		case 'qexpr':
			return { chunks: { quote: 'double', chunks: [{ expression: { expr: J(v.e), span: SP } }] } };
		case 'concat':
			return {
				chunks: {
					quote: 'double',
					chunks: v.parts.map((p) =>
						'e' in p ? { expression: { expr: J(p.e), span: SP } } : { text: { raw: p.s, data: p.s, span: SP } }
					)
				}
			};
	}
	throw new Error(v.t);
}

function avalSrc(v) {
	switch (v.t) {
		case 'bool':
			return '';
		case 'str':
			return `="${v.s}"`;
		case 'expr':
			return `={${v.e}}`;
		case 'qexpr':
			return `="{${v.e}}"`;
		case 'concat':
			return `="${v.parts.map((p) => ('e' in p ? `{${p.e}}` : p.s)).join('')}"`;
	}
	throw new Error(v.t);
}

function attrAst(a) {
	if (a.t === 'attr') return { attribute: { a: { name: a.name, nameSpan: SP, value: avalAst(a.v), span: SP } } };
	if (a.t === 'bind')
		return { directive: { d: { kind: 'bind', name: a.name, modifiers: [], value: avalAst({ t: 'expr', e: a.e }), nameSpan: SP, span: SP } } };
	if (a.t === 'trans')
		return { directive: { d: { kind: 'transition', name: a.name, modifiers: a.mods ?? [], value: null, nameSpan: SP, span: SP } } };
	const kind = a.t === 'class' ? 'class_' : 'style';
	return {
		directive: {
			d: {
				kind,
				name: a.name,
				modifiers: a.important ? ['important'] : [],
				value: a.v ? avalAst(a.v) : null,
				nameSpan: SP,
				span: SP
			}
		}
	};
}

function attrSrc(a) {
	if (a.t === 'attr') return ` ${a.name}${avalSrc(a.v)}`;
	if (a.t === 'bind') return ` bind:${a.name}={${a.e}}`;
	if (a.t === 'trans') return ` transition:${a.name}${(a.mods ?? []).map((m) => '|' + m).join('')}`;
	const pre = a.t === 'class' ? 'class' : 'style';
	return ` ${pre}:${a.name}${a.important ? '|important' : ''}${a.v ? avalSrc(a.v) : ''}`;
}

function ast(nodes) {
	return nodes.map(nodeAst);
}

function nodeAst(n) {
	switch (n.t) {
		case 'text':
			return { text: { t: { raw: n.s, data: n.s, span: SP } } };
		case 'expr':
			return { expressionTag: { t: { expr: J(n.e), span: SP } } };
		case 'html':
			return { htmlTag: { t: { expr: J(n.e), span: SP } } };
		case 'el':
			return {
				element: {
					e: { form: 'regular', name: n.name, nameSpan: SP, attributes: n.attrs.map(attrAst), children: ast(n.kids), ending: 'endTag', span: SP }
				}
			};
		case 'comp':
			return {
				element: {
					e: { form: 'component', name: n.name, nameSpan: SP, attributes: n.attrs.map(attrAst), children: ast(n.kids), ending: 'endTag', span: SP }
				}
			};
		case 'dyn':
			return {
				element: {
					e: {
						form: { special: { kind: 'element' } },
						name: 'svelte:element',
						nameSpan: SP,
						attributes: [attrAst({ t: 'attr', name: 'this', v: { t: 'expr', e: n.tag } }), ...n.attrs.map(attrAst)],
						children: ast(n.kids),
						ending: 'endTag',
						span: SP
					}
				}
			};
		case 'special':
			return {
				element: {
					e: {
						form: { special: { kind: n.kind } },
						name: `svelte:${n.kind}`,
						nameSpan: SP,
						attributes: n.attrs.map(attrAst),
						children: ast(n.kids ?? []),
						ending: n.kids?.length ? 'endTag' : 'selfClosing',
						span: SP
					}
				}
			};
		case 'boundary':
			return {
				element: {
					e: { form: { special: { kind: 'boundary' } }, name: 'svelte:boundary', nameSpan: SP, attributes: [], children: ast(n.kids), ending: 'endTag', span: SP }
				}
			};
		case 'if':
			return {
				ifBlock: {
					b: { branches: n.branches.map((b) => ({ test: J(b.test), body: ast(b.kids), span: SP })), alternate: n.alt ? ast(n.alt) : null, span: SP }
				}
			};
		case 'each':
			return {
				eachBlock: {
					b: {
						expression: J(n.coll),
						context: n.ctx ? J(n.ctx, 'pattern') : null,
						index: n.idx ? { name: n.idx, span: SP } : null,
						key: n.key ? J(n.key) : null,
						body: ast(n.kids),
						fallback: n.fb ? ast(n.fb) : null,
						span: SP
					}
				}
			};
		case 'key':
			return { keyBlock: { b: { expression: J(n.e), body: ast(n.kids), span: SP } } };
		case 'await':
			return {
				awaitBlock: {
					b: {
						expression: J(n.e),
						pending: null,
						thenClause: { pattern: n.pat ? J(n.pat, 'pattern') : null, body: ast(n.kids), inOpeningTag: true, span: SP },
						catchClause: null,
						span: SP
					}
				}
			};
		case 'snippet':
			return { snippetBlock: { b: { name: { name: n.name, span: SP }, typeParameters: null, parameters: J(n.params, 'parameters'), body: ast(n.kids), span: SP } } };
		case 'render':
			return { renderTag: { t: { expr: J(n.call), span: SP } } };
		case 'const':
			return { constTag: { t: { pattern: J(n.pat, 'pattern'), init: J(n.init), span: SP } } };
	}
	throw new Error(n.t);
}

/** Void elements, written with `/>` (sec-void-elements). */
const VOID = ['input', 'meta', 'br', 'hr', 'img'];

function src(nodes) {
	return nodes.map(nodeSrc).join('');
}

function nodeSrc(n) {
	switch (n.t) {
		case 'text':
			return n.s;
		case 'expr':
			return `{${n.e}}`;
		case 'html':
			return `{@html ${n.e}}`;
		case 'el':
			return VOID.includes(n.name)
				? `<${n.name}${n.attrs.map(attrSrc).join('')} />`
				: `<${n.name}${n.attrs.map(attrSrc).join('')}>${src(n.kids)}</${n.name}>`;
		case 'special':
			return n.kids?.length
				? `<svelte:${n.kind}${n.attrs.map(attrSrc).join('')}>${src(n.kids)}</svelte:${n.kind}>`
				: `<svelte:${n.kind}${n.attrs.map(attrSrc).join('')} />`;
		case 'comp':
			return n.kids.length
				? `<${n.name}${n.attrs.map(attrSrc).join('')}>${src(n.kids)}</${n.name}>`
				: `<${n.name}${n.attrs.map(attrSrc).join('')} />`;
		case 'dyn':
			return `<svelte:element this={${n.tag}}${n.attrs.map(attrSrc).join('')}>${src(n.kids)}</svelte:element>`;
		case 'boundary':
			return `<svelte:boundary>${src(n.kids)}</svelte:boundary>`;
		case 'if':
			return (
				n.branches.map((b, i) => `{${i === 0 ? '#if' : ':else if'} ${b.test}}${src(b.kids)}`).join('') +
				(n.alt ? `{:else}${src(n.alt)}` : '') +
				'{/if}'
			);
		case 'each':
			return (
				`{#each ${n.coll}${n.ctx ? ` as ${n.ctx}` : ''}${n.idx ? `, ${n.idx}` : ''}${n.key ? ` (${n.key})` : ''}}` +
				src(n.kids) +
				(n.fb ? `{:else}${src(n.fb)}` : '') +
				'{/each}'
			);
		case 'key':
			return `{#key ${n.e}}${src(n.kids)}{/key}`;
		case 'await':
			return `{#await ${n.e} then${n.pat ? ` ${n.pat}` : ''}}${src(n.kids)}{/await}`;
		case 'snippet':
			return `{#snippet ${n.name}(${n.params})}${src(n.kids)}{/snippet}`;
		case 'render':
			return `{@render ${n.call}}`;
		case 'const':
			return `{@const ${n.pat} = ${n.init}}`;
	}
	throw new Error(n.t);
}

// ---------------------------------------------------------------------------------------------
// What a program exercises. Each family lists candidate requirement ids with a predicate on the
// program's steps (`prog.steps`, the values of the state variables) and the model's result
// (`res.steps`); a test is tagged with one of the candidates whose predicate holds, so that its
// requirement is exercised by the program and not only named.

/** The value of a tiny-language expression (which is also JavaScript) in the values of a step. */
function ev(e, st, extra = {}) {
	const env = { ...st, ...extra };
	return new Function(...Object.keys(env), `return (${e});`)(...Object.values(env));
}
/** Whether some step satisfies f. */
const anyStep = (prog, f) => prog.steps.some((st) => f(st));
/** Whether some pair of consecutive steps satisfies f. */
const anyPair = (prog, f) => prog.steps.slice(1).some((st, i) => f(prog.steps[i], st));
/** Whether the model's DOM changes between two consecutive steps. */
const htmlChanges = (res) => res.steps.slice(1).some((s, i) => s.html !== res.steps[i].html);
const same = (x, y) => JSON.stringify(x) === JSON.stringify(y);

/** Clsx (sec-toclassvalue) on the values of the tiny language. */
function clsx(v) {
	if (typeof v === 'string' || typeof v === 'number') return String(v);
	if (Array.isArray(v)) return v.filter(Boolean).map(clsx).filter(Boolean).join(' ');
	if (v && typeof v === 'object') return Object.keys(v).filter((k) => v[k]).join(' ');
	return '';
}

/** The String value of an attribute value of the generator in a step (null: no attribute). */
function avalStr(v, st) {
	switch (v.t) {
		case 'bool':
			return '';
		case 'str':
			return v.s;
		case 'expr':
		case 'qexpr': {
			const x = ev(v.e, st);
			return x == null ? null : String(x);
		}
		case 'concat':
			return v.parts.map((p) => ('e' in p ? String(ev(p.e, st)) : p.s)).join('');
	}
	throw new Error(v.t);
}

// ---------------------------------------------------------------------------------------------
// Program families. Each returns { reqs, desc, nodes, child?, boundary? }.

const el = (name, attrs, kids) => ({ t: 'el', name, attrs, kids });
const text = (s) => ({ t: 'text', s });
const expr = (e) => ({ t: 'expr', e });
const STATE = Object.entries(VARS).map(([name, type]) => ({ name, type }));

/** A small fragment for the content of a block: elements, text and expression tags. */
function leaf(r, scope, depth = 0) {
	const k = r.int(0, depth > 1 ? 2 : 4);
	if (k === 0) return [expr(textExpr(r, scope))];
	if (k === 1) return [text(r.pick(['x', 'y z', 'w'])), expr(textExpr(r, scope))];
	if (k === 2) return [el(r.pick(['span', 'b', 'i']), [], [expr(textExpr(r, scope))])];
	if (k === 3)
		return [el('div', r.bool() ? [{ t: 'attr', name: 'data-v', v: { t: 'expr', e: textExpr(r, scope) } }] : [], leaf(r, scope, depth + 1))];
	return [el('em', [], [text('e')]), expr(textExpr(r, scope))];
}

const families = {
	text(r) {
		const nodes = [];
		for (let i = 0; i < r.int(1, 3); i++) {
			nodes.push(el(r.pick(['div', 'span']), [], [text(r.pick(['n: ', 'v ', ''])), expr(textExpr(r, STATE)), ...(r.bool() ? [text(' / '), expr(textExpr(r, STATE))] : [])]));
		}
		const nullable = r.bool(0.3);
		if (nullable) nodes.push(expr(`f ? null : ${intExpr(r, STATE)}`));
		return {
			reqs: [
				['markup.expression-tag.stringify', true],
				['markup.expression-tag.update', (p, res) => htmlChanges(res)],
				['markup.expression-tag.nullish', (p) => nullable && anyStep(p, (st) => st.f)],
				['markup.fragment.order', true]
			],
			desc: 'Text runs with expression tags are rendered and updated as the model computes',
			nodes
		};
	},
	attrs(r) {
		const attrs = [
			{ t: 'attr', name: 'data-n', v: { t: 'expr', e: intExpr(r, STATE) } },
			{ t: 'attr', name: 'title', v: { t: 'expr', e: `f ? null : ${strExpr(r, STATE)}` } },
			{ t: 'attr', name: 'aria-label', v: { t: 'concat', parts: [{ s: 'n' }, { e: intExpr(r, STATE) }, { s: '-' }, { e: strExpr(r, STATE) }] } },
			{ t: 'attr', name: 'id', v: { t: 'str', s: 'k' } },
			{ t: 'attr', name: 'data-q', v: { t: 'qexpr', e: strExpr(r, STATE) } },
			{ t: 'attr', name: 'hidden', v: { t: 'bool' } }
		];
		const chosen = r.shuffle(attrs).slice(0, r.int(2, 4));
		const has = (...names) => chosen.some((a) => names.includes(a.name));
		return {
			reqs: [
				['attr.runtime.update', (p) => anyPair(p, (a, b) => chosen.some((at) => avalStr(at.v, a) !== avalStr(at.v, b)))],
				['attr.eval.concatenation', has('aria-label')],
				['attr.runtime.nullish-removed', (p) => has('title') && anyStep(p, (st) => st.f)],
				['attr.runtime.static', has('id', 'hidden')],
				['attr.eval.single-expression', has('data-n', 'data-q')]
			],
			desc: 'Attributes are applied and updated as the model computes',
			nodes: [el('div', chosen, leaf(r, STATE))]
		};
	},
	klass(r) {
		const base = r.pick([
			{ kind: 'arr', a: { t: 'attr', name: 'class', v: { t: 'expr', e: `[${strExpr(r, STATE)}, f && 'on', { big: a > 4, small: a < 5 }]` } } },
			{ kind: 'obj', a: { t: 'attr', name: 'class', v: { t: 'expr', e: `{ p: f, q: !f, r: b > 3 }` } } },
			{ kind: 'str', a: { t: 'attr', name: 'class', v: { t: 'str', s: 'p q' } } },
			{ kind: 'concat', a: { t: 'attr', name: 'class', v: { t: 'concat', parts: [{ s: 'p ' }, { e: `f ? 'on' : 'off'` }] } } },
			{ kind: 'nullable', a: { t: 'attr', name: 'class', v: { t: 'expr', e: `f ? null : 'p'` } } },
			{ kind: 'bool', a: { t: 'attr', name: 'class', v: { t: 'bool' } } },
			{ kind: 'empty', a: { t: 'attr', name: 'class', v: { t: 'str', s: '' } } },
			null
		]);
		const dirs = [];
		for (const name of r.shuffle(['p', 'on', 'big', 'z']).slice(0, r.int(base ? 0 : 1, 2)))
			dirs.push({ t: 'class', name, v: { t: 'expr', e: boolExpr(r, STATE) } });
		const baseStr = (st) => {
			if (!base) return null;
			const v = base.a.v;
			if (v.t === 'expr') {
				const x = ev(v.e, st);
				return base.kind === 'nullable' ? x : clsx(x);
			}
			return avalStr(v, st);
		};
		const tokens = (st) => (baseStr(st) ?? '').split(/\s+/).filter(Boolean);
		const on = (d, st) => !!ev(d.v.e, st);
		return {
			reqs: [
				['attr.class.object', !!base && (base.kind === 'obj' || base.kind === 'arr')],
				['attr.class.array', !!base && base.kind === 'arr'],
				['attr.class.update', (p) => !!base && anyPair(p, (a, b) => baseStr(a) !== baseStr(b))],
				['attr.class.nullish', (p) => !!base && base.kind === 'nullable' && anyStep(p, (st) => st.f)],
				['attr.class.string', !!base && (base.kind === 'str' || base.kind === 'concat')],
				['attr.class.static-empty', !!base && (base.kind === 'bool' || base.kind === 'empty') && !dirs.length],
				['class.truthy', dirs.length > 0],
				['class.precedence', (p) => anyStep(p, (st) => dirs.some((d) => !on(d, st) && tokens(st).includes(d.name)))],
				['class.update', (p) => anyPair(p, (a, b) => dirs.some((d) => on(d, a) !== on(d, b)))],
				['class.set', (p) => anyStep(p, (st) => dirs.some((d) => on(d, st)))]
			],
			desc: 'The class attribute and class: directives give the class list that the model computes',
			nodes: [el('span', [...(base ? [base.a] : []), ...dirs], [expr('a')])]
		};
	},
	style(r) {
		const base = r.pick([
			{ kind: 'static', a: { t: 'attr', name: 'style', v: { t: 'str', s: 'color: blue; display: block' } } },
			{ kind: 'nullable', a: { t: 'attr', name: 'style', v: { t: 'expr', e: `f ? 'display: none' : null` } } },
			null
		]);
		const dirs = [{ t: 'style', name: 'color', v: { t: 'expr', e: `f ? 'red' : null` }, important: r.bool(0.3) }];
		const bg = r.bool();
		if (bg) dirs.push({ t: 'style', name: 'background-color', v: { t: 'expr', e: `a > 4 ? 'green' : 'yellow'` } });
		return {
			reqs: [
				['style.set', (p) => bg || anyStep(p, (st) => st.f)],
				['style.absent', (p) => anyStep(p, (st) => !st.f)],
				['style.precedence', !!base && base.kind === 'static'],
				['style.update', (p) => anyPair(p, (a, b) => a.f !== b.f || (bg && a.a > 4 !== b.a > 4))],
				['style.important', (p) => dirs[0].important && anyStep(p, (st) => st.f)]
			],
			desc: 'style attributes and style: directives give the inline style that the model computes',
			nodes: [el('div', [...(base ? [base.a] : []), ...dirs], [text('s')])]
		};
	},
	ifblock(r) {
		const n = r.int(1, 3);
		const branches = [];
		for (let i = 0; i < n; i++) branches.push({ test: r.bool(0.7) ? boolExpr(r, STATE) : intExpr(r, STATE), kids: leaf(r, STATE) });
		const alt = r.bool() ? leaf(r, STATE) : null;
		const sel = (st) => {
			const i = branches.findIndex((b) => ev(b.test, st));
			return i >= 0 ? i : alt ? n : -1;
		};
		return {
			reqs: [
				['if.select', true],
				['if.update.same-branch', (p) => anyPair(p, (a, b) => sel(a) === sel(b) && sel(a) >= 0)],
				['if.update.switch', (p) => anyPair(p, (a, b) => sel(a) !== sel(b))],
				['if.truthiness', (p) => anyStep(p, (st) => branches.some((b) => typeof ev(b.test, st) !== 'boolean'))]
			],
			desc: 'If blocks select the branch, keep it while selected and recreate it when it changes, as the model does',
			nodes: [el('div', [], [{ t: 'if', branches, alt }])]
		};
	},
	each(r) {
		const keyed = r.bool(0.6);
		const objs = r.bool();
		const ctx = objs ? r.pick(['item', '{ id, t }']) : 'x';
		const scope = [...STATE, ...(objs ? (ctx === 'item' ? [] : [{ name: 'id', type: 'int' }, { name: 't', type: 'str' }]) : [{ name: 'x', type: 'int' }]), { name: 'i', type: 'int' }];
		const item = objs
			? ctx === 'item'
				? [el('li', [{ t: 'attr', name: 'data-id', v: { t: 'expr', e: 'item.id' } }], [expr('item.t'), text(':'), expr('i')])]
				: [el('li', [{ t: 'attr', name: 'data-id', v: { t: 'expr', e: 'id' } }], [expr('t'), text(':'), expr('i')])]
			: [el('li', [], [expr('x'), text(':'), expr('i')]), ...(r.bool() ? leaf(r, scope) : [])];
		const key = keyed ? (objs ? (ctx === 'item' ? 'item.id' : 'id') : 'x') : null;
		const list = (st) => (objs ? st.os : st.xs);
		const keys = (st) => list(st).map((x) => (objs ? x.id : x));
		const common = (a, b) => keys(b).filter((k) => keys(a).includes(k));
		return {
			reqs: keyed
				? [
						['each.keyed.reuse', (p) => anyPair(p, (a, b) => common(a, b).length > 0)],
						['each.keyed.order', (p) => anyPair(p, (a, b) => !same(keys(a).filter((k) => keys(b).includes(k)), common(a, b)))],
						['each.keyed.insert', (p) => anyPair(p, (a, b) => keys(b).some((k) => !keys(a).includes(k)))],
						['each.keyed.remove', (p) => anyPair(p, (a, b) => keys(a).some((k) => !keys(b).includes(k)))],
						['each.keyed.index', (p) => anyPair(p, (a, b) => common(a, b).some((k) => keys(a).indexOf(k) !== keys(b).indexOf(k)))],
						['each.keyed.value-update', (p) => objs && anyPair(p, (a, b) => common(a, b).some((k) => a.os.find((o) => o.id === k).t !== b.os.find((o) => o.id === k).t))],
						['each.key.equality', (p) => anyPair(p, (a, b) => common(a, b).length > 0)],
						['each.render', true, 'fallback']
					]
				: [
						['each.render', true],
						['each.unkeyed.positional', (p) => anyPair(p, (a, b) => Math.min(list(a).length, list(b).length) > 0)],
						['each.unkeyed.grow', (p) => anyPair(p, (a, b) => list(b).length > list(a).length)],
						['each.unkeyed.shrink', (p) => anyPair(p, (a, b) => list(b).length < list(a).length)],
						['each.item.reactive', (p) => anyPair(p, (a, b) => list(b).some((x, i) => i < list(a).length && !same(x, list(a)[i])))],
						['each.collection.array', true]
					],
			desc: `${keyed ? 'Keyed' : 'Unkeyed'} each blocks render and reconcile their items as the model does`,
			nodes: [el('ul', [], [{ t: 'each', coll: objs ? 'os' : 'xs', ctx, idx: 'i', key, kids: item, fb: r.bool() ? [el('li', [], [text('none')])] : null }])]
		};
	},
	eachFallback(r) {
		const coll = r.pick(['xs', 'f ? xs : null', 'xs.length > 2 ? xs : []']);
		const ctx = r.bool(0.8) ? 'x' : null;
		return {
			reqs: [
				['each.fallback', (p) => anyStep(p, (st) => (ev(coll, st) ?? []).length === 0)],
				['each.collection.nullish', (p) => anyStep(p, (st) => ev(coll, st) == null)],
				['each.no-context', ctx === null]
			],
			desc: 'An each block shows its else fragment for an empty list, as the model does',
			// one step has an empty list
			adjust: (st, r2) => {
				st[r2.int(0, st.length - 1)].xs = [];
			},
			nodes: [el('div', [], [{ t: 'each', coll, ctx, idx: null, key: null, kids: [el('i', [], [text('*')])], fb: [el('b', [], [text('empty')])] }])]
		};
	},
	key(r) {
		const e = r.pick(['a', 'f', 's', 'a % 2']);
		return {
			reqs: [
				['key.change', (p) => anyPair(p, (a, b) => ev(e, a) !== ev(e, b))],
				['key.same', (p) => anyPair(p, (a, b) => ev(e, a) === ev(e, b))],
				['key.initial', true]
			],
			desc: 'A key block keeps its content while the key is the same and recreates it when it changes, as the model does',
			nodes: [el('div', [], [{ t: 'key', e, kids: leaf(r, STATE) }])]
		};
	},
	await(r) {
		const e = r.pick(['a', 's', 'os']);
		return {
			reqs: [
				['await.non-thenable', true],
				['await.then-update', (p) => anyPair(p, (a, b) => !same(ev(e, a), ev(e, b)))]
			],
			desc: 'An await block with a value that is not a thenable renders its then clause, as the model does',
			nodes: [el('div', [], [{ t: 'await', e, pat: 'v', kids: [el('span', [], [expr(r.pick(['v', 'v.length', "v + ''"]))])] }])]
		};
	},
	snippet(r) {
		const closure = r.bool();
		const second = r.bool();
		const inIf = r.bool();
		return {
			reqs: [
				['snippet.render.body', true],
				['snippet.params.values', true],
				['render.args-reactive', (p, res) => htmlChanges(res)],
				['snippet.scope.closure', closure],
				['snippet.render.instances', (p) => second || (inIf && anyStep(p, (st) => st.f))],
				['render.renders', true]
			],
			desc: 'Snippets rendered by render tags show their body with the arguments, as the model does',
			nodes: [
				{ t: 'snippet', name: 'row', params: 'p, q', kids: [el('span', [], [expr('p'), text('-'), expr('q'), ...(closure ? [text('/'), expr(textExpr(r, STATE))] : [])])] },
				el('div', [], [{ t: 'render', call: `row(${intExpr(r, STATE)}, ${strExpr(r, STATE)})` }]),
				...(second ? [el('div', [], [{ t: 'render', call: `row(${intExpr(r, STATE)}, 'k')` }])] : []),
				...(inIf ? [{ t: 'if', branches: [{ test: 'f', kids: [{ t: 'render', call: "row(a, 'z')" }] }], alt: null }] : [])
			]
		};
	},
	component(r) {
		const withChildren = r.bool(0.6);
		const withSnippet = r.bool(0.5);
		const kids = [];
		if (withSnippet) kids.push({ t: 'snippet', name: 'row', params: 'n', kids: [el('i', [], [expr('n')])] });
		if (withChildren) kids.push(el('b', [], [expr(textExpr(r, STATE))]));
		const x = intExpr(r, STATE);
		const y = r.pick([null, strExpr(r, STATE), `f ? undefined : ${strExpr(r, STATE)}`]);
		return {
			reqs: [
				['component.props.children', withChildren],
				['component.props.live', (p, res) => htmlChanges(res)],
				['component.instance.in-place', true],
				['component.props.snippets', (p) => withSnippet && anyStep(p, (st) => ev(x, st) > 3)],
				['component.props.attribute-value', true],
				['props.fallback.undefined', (p) => y === null || anyStep(p, (st) => ev(y, st) === undefined)]
			],
			desc: 'A component instance receives its props, snippet props and children, as the model does',
			nodes: [el('div', [], [{ t: 'comp', name: 'Child', attrs: [{ t: 'attr', name: 'x', v: { t: 'expr', e: x } }, ...(y ? [{ t: 'attr', name: 'y', v: { t: 'expr', e: y } }] : [])], kids }])],
			child: {
				props: [{ name: 'x', default: null }, { name: 'y', default: "'dflt'" }, { name: 'children', default: null }, { name: 'row', default: null }],
				nodes: [
					el('span', [{ t: 'attr', name: 'data-x', v: { t: 'expr', e: 'x' } }], [expr('y')]),
					{ t: 'render', call: 'children?.()' },
					{ t: 'if', branches: [{ test: 'x > 3', kids: [{ t: 'render', call: 'row?.(x)' }] }], alt: null }
				],
				src: `<script>\n\tlet { x, y = 'dflt', children, row } = $props();\n</script>\n\n`
			}
		};
	},
	dynamic(r) {
		return {
			reqs: [
				['svelte-element.create', (p) => anyStep(p, (st) => st.tag)],
				['svelte-element.tag-change', (p) => anyPair(p, (a, b) => a.tag && b.tag && a.tag !== b.tag)],
				['svelte-element.tag-same', (p) => anyPair(p, (a, b) => a.tag && a.tag === b.tag)],
				['svelte-element.falsy', (p) => anyStep(p, (st) => !st.tag)],
				['svelte-element.tag-toggle', (p) => anyPair(p, (a, b) => !a.tag !== !b.tag)],
				['svelte-element.attributes', (p) => anyStep(p, (st) => st.tag)],
				['svelte-element.ns.svg-tag', (p) => anyStep(p, (st) => st.tag === 'svg')]
			],
			desc: 'svelte:element creates, keeps and recreates its element with the tag, as the model does',
			clientOnly: (st) =>
				st[0].tag === 'svg'
					? 'the server renders an svg element with HTML content, which the HTML parser moves out of the svg element, so only the client mode runs'
					: null,
			nodes: [el('div', [], [{ t: 'dyn', tag: 'tag', attrs: [{ t: 'attr', name: 'data-a', v: { t: 'expr', e: 'a' } }, { t: 'class', name: 'on', v: { t: 'expr', e: 'f' } }], kids: leaf(r, STATE) }])]
		};
	},
	boundary(r) {
		const failedAt = (res, i) => res.steps[i].html.includes('<b>failed</b>');
		return {
			reqs: [
				['svelte-boundary.content', (p, res) => !failedAt(res, 0)],
				['svelte-boundary.catch.render', (p, res) => failedAt(res, 0)],
				['svelte-boundary.failed', (p, res) => res.steps.some((s, i) => failedAt(res, i))],
				['svelte-boundary.catch.update', (p, res) => res.steps.some((s, i) => i > 0 && failedAt(res, i) && !failedAt(res, i - 1))]
			],
			desc: 'A boundary renders its content, or its failed snippet when the content throws, as the model does',
			nodes: [
				el('div', [], [
					{
						t: 'boundary',
						kids: [{ t: 'snippet', name: 'failed', params: 'e', kids: [el('b', [], [text('failed')])] }, el('span', [], [expr('o.t'), text(':'), expr('a')])]
					}
				])
			],
			boundary: true
		};
	},
	consttag(r) {
		return {
			reqs: [
				['const.value', true],
				['const.reactive', (p, res) => htmlChanges(res)],
				['const.before-use', true]
			],
			desc: 'Const tags bind the values of their initializers, as the model does',
			nodes: [
				el('ul', [], [
					{ t: 'each', coll: 'xs', ctx: 'x', idx: null, key: r.bool() ? 'x' : null, kids: [el('li', [], [expr('d'), text('|'), expr('w')]), { t: 'const', pat: '{ d, w }', init: `{ d: x * 2, w: ${strExpr(r, STATE)} }` }], fb: null }
				])
			]
		};
	},
	html(r) {
		const e = r.pick(['s', 'f ? null : s', 'a', "s + ' &amp; ' + a", "s + ' & ' + a"]);
		const alone = r.bool();
		return {
			reqs: [
				['html-tag.insert', true],
				['html-tag.update', (p) => anyPair(p, (a, b) => ev(e, a) !== ev(e, b))],
				['html-tag.nullish', (p) => anyStep(p, (st) => ev(e, st) == null)],
				['html-tag.tostring', (p) => anyStep(p, (st) => typeof ev(e, st) === 'number')]
			],
			desc: 'HTML tags insert the String of their value, and keep their nodes while the value is the same, as the model does',
			nodes: [el('div', [], alone ? [{ t: 'html', e }] : [text('['), { t: 'html', e }, text(']')])]
		};
	},
	mixed(r) {
		const has = { if: false, each: false, key: false };
		const block = (depth) => {
			const k = r.int(0, depth > 1 ? 1 : 5);
			if (k <= 1) return leaf(r, STATE, depth);
			if (k === 2) {
				has.if = true;
				return [{ t: 'if', branches: [{ test: boolExpr(r, STATE), kids: block(depth + 1) }], alt: r.bool() ? block(depth + 1) : null }];
			}
			if (k === 3) {
				has.each = true;
				return [el('section', [], [{ t: 'each', coll: 'xs', ctx: 'x', idx: null, key: r.bool() ? 'x' : null, kids: [el('span', [], [expr('x')]), ...block(depth + 1)], fb: null }])];
			}
			if (k === 4) {
				has.key = true;
				return [{ t: 'key', e: 'b', kids: block(depth + 1) }];
			}
			return [el('div', [{ t: 'attr', name: 'data-s', v: { t: 'expr', e: strExpr(r, STATE) } }], block(depth + 1))];
		};
		const nodes = [el('div', [], [...block(0), ...block(0)])];
		return {
			reqs: [
				['markup.fragment.order', true],
				['if.select', has.if],
				['each.render', has.each],
				['key.same', (p) => has.key && anyPair(p, (a, b) => a.b === b.b)]
			],
			desc: 'Nested blocks and elements render and update as the model computes',
			nodes
		};
	},
	events(r) {
		const stopE = () => r.pick(['false', 'false', 'true', 'f', 'a > 4']);
		const handler = (l) => ({ t: 'attr', name: 'onclick', v: { t: 'expr', e: `H('${l}', ${stopE()})` } });
		// a handler that is null while f holds (event.handler.nullish)
		const nullH = r.bool(0.35);
		// two instances of a child component with a svelte:window handler, the first one created
		// when f becomes true: its listener is added last (event.special.parent-first)
		const kids = r.bool(0.4);
		const blk = r.pick([
			{ t: 'if', branches: [{ test: boolExpr(r, STATE), kids: [el('em', [handler('e')], [text('e')])] }], alt: [el('u', [], [text('u')])] },
			{
				t: 'each',
				coll: 'xs',
				ctx: 'x',
				idx: null,
				key: r.bool() ? 'x' : null,
				kids: [el('i', [{ t: 'attr', name: 'onclick', v: { t: 'expr', e: "H('i' + x, x % 2 === 0)" } }], [expr('x')])],
				fb: null
			}
		]);
		const doc = r.bool(0.6);
		const body = r.bool(0.6);
		const labels = (res) => res.steps.flatMap((s) => s.clicks.flat());
		return {
			reqs: [
				['event.delegate.path-order', (p, res) => res.steps.some((s) => s.clicks.some((c) => c.length > 1))],
				['event.delegate.stop', (p, res) => res.steps.some((s) => s.clicks.some((c) => c.length > 0 && c[c.length - 1] !== 'w'))],
				['event.special.after-delegated', (p, res) => res.steps.some((s) => s.clicks.some((c) => c.length > 1 && c[c.length - 1] === 'w'))],
				['svelte-window.event', (p, res) => labels(res).includes('w')],
				['svelte-document.event', (p, res) => doc && labels(res).includes('doc')],
				['svelte-body.event', (p, res) => body && labels(res).includes('body')],
				['event.handler.nullish', (p) => nullH && anyStep(p, (st) => st.f)],
				['event.special.parent-first', (p, res) => kids && labels(res).includes('ka')],
				['event.attr.type', true]
			],
			desc: 'A click runs the handlers of the event path in order and stops at stopPropagation, as the model dispatches it',
			specials: [
				{ t: 'special', kind: 'window', attrs: [{ t: 'attr', name: 'onclick', v: { t: 'expr', e: "H('w', false)" } }] },
				...(doc ? [{ t: 'special', kind: 'document', attrs: [{ t: 'attr', name: 'onclick', v: { t: 'expr', e: `H('doc', ${stopE()})` } }] }] : []),
				...(body ? [{ t: 'special', kind: 'body', attrs: [{ t: 'attr', name: 'onclick', v: { t: 'expr', e: `H('body', ${stopE()})` } }] }] : [])
			],
			handlers: true,
			nodes: [
				el('div', [handler('d')], [
					el('section', r.bool() ? [handler('c')] : [], [el('span', r.bool(0.7) ? [handler('s')] : [], [expr(textExpr(r, STATE))]), el('b', [], [text('b')]), blk]),
					el('p', [nullH ? { t: 'attr', name: 'onclick', v: { t: 'expr', e: `f ? null : H('p', ${stopE()})` } } : handler('p')], [text('p')]),
					...(kids
						? [
								{ t: 'if', branches: [{ test: 'f', kids: [{ t: 'comp', name: 'Child', attrs: [{ t: 'attr', name: 'l', v: { t: 'str', s: 'ka' } }], kids: [] }] }], alt: null },
								{ t: 'comp', name: 'Child', attrs: [{ t: 'attr', name: 'l', v: { t: 'str', s: 'kb' } }], kids: [] }
							]
						: [])
				])
			],
			...(kids
				? {
						child: {
							props: [{ name: 'l', default: null }],
							nodes: [
								{ t: 'special', kind: 'window', attrs: [{ t: 'attr', name: 'onclick', v: { t: 'expr', e: 'H(l, false)' } }] },
								el('i', [], [expr('l')])
							],
							src: `<script>\n\tlet { l } = $props();\n\t// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)\n\tconst H = (label, stop) => (e) => {\n\t\tconsole.log(label);\n\t\tif (stop) e.stopPropagation();\n\t};\n</script>\n\n`
						}
					}
				: {})
		};
	},
	binding(r) {
		const cb = r.bool(0.5);
		// the checkbox is bound to the Boolean f or to the integer a (ToBoolean, bind.checked.initial)
		const cbVar = cb && r.bool(0.4) ? 'a' : 'f';
		// the bound string is null at some steps (bind.value.initial)
		const nulls = r.bool(0.4);
		return {
			reqs: [
				['bind.value.input-event', (p) => p.domSteps.some((d) => d && 'value' in d)],
				['bind.checked.change-event', (p) => p.domSteps.some((d) => d && 'checked' in d)],
				['bind.runtime.update', (p) => p.domSteps.some((d) => d)],
				['bind.value.property', true],
				['bind.value.initial', (p) => !nulls || anyStep(p, (st) => st.s === null)],
				['bind.checked.initial', (p) => cb && (cbVar === 'f' || anyStep(p, (st) => typeof st.a === 'number'))]
			],
			desc: 'Two-way bindings write the element value to the state, and the DOM follows the state, as the model computes',
			bound: true,
			dom: cb ? ['value', 'checked'] : ['value'],
			cbVar,
			adjust: nulls
				? (st, r2, domSteps) => {
						// a button step assigns null to s, which stays null until it is assigned again
						for (let i = 1; i < st.length; i++) {
							if (domSteps[i] || !r2.bool(0.4)) continue;
							const old = st[i].s;
							for (let j = i; j < st.length && st[j].s === old && !(domSteps[j] && 'value' in domSteps[j]); j++) st[j].s = null;
						}
					}
				: undefined,
			nodes: [
				el('div', [], [
					el('input', [{ t: 'bind', name: 'value', e: 's' }], []),
					...(cb ? [el('input', [{ t: 'attr', name: 'type', v: { t: 'str', s: 'checkbox' } }, { t: 'bind', name: 'checked', e: cbVar }], [])] : []),
					el('p', [], [expr('s'), text('|'), expr(cbVar)]),
					{ t: 'if', branches: [{ test: cbVar, kids: [el('b', [], [expr("s + '!'")])] }], alt: [el('i', [], [text('off')])] }
				])
			]
		};
	},
	head(r) {
		const meta = (name, content) => el('meta', [{ t: 'attr', name: 'data-gen', v: { t: 'str', s: 'x' } }, { t: 'attr', name: 'name', v: { t: 'str', s: name } }, { t: 'attr', name: 'content', v: content }], []);
		const title = r.bool(0.7);
		// two title elements whose texts change exactly when a or s changes
		// (svelte-head.title.client-several)
		const two = title && r.bool(0.5);
		const cond = r.bool();
		return {
			reqs: [
				['svelte-head.client.insert', true],
				['svelte-head.client.reactive', (p, res) => res.steps.slice(1).some((s, i) => s.head !== res.steps[i].head || s.title !== res.steps[i].title)],
				['svelte-head.title.client', title && !two],
				['svelte-head.title.client-several', two]
			],
			desc: 'The content of svelte:head is inserted into the head and updated, and a title element sets the document title, as the model computes',
			specials: [
				{
					t: 'special',
					kind: 'head',
					attrs: [],
					kids: [
						...(two
							? [el('title', [], [text('T '), expr('a')]), el('title', [], [text('U '), expr('s')])]
							: title
								? [el('title', [], [text('T '), expr(textExpr(r, STATE))])]
								: []),
						meta('g', { t: 'expr', e: strExpr(r, STATE) }),
						...(cond ? [{ t: 'if', branches: [{ test: 'f', kids: [meta('h', { t: 'str', s: 'on' })] }], alt: null }] : [])
					]
				}
			],
			head: true,
			nodes: leaf(r, STATE)
		};
	},
	transition(r) {
		const trans = () => ({ t: 'trans', name: 'fade_', mods: r.bool() ? ['global'] : [] });
		const ifb = r.bool();
		return {
			reqs: [
				['transition.outro.wait', (p, res) => res.steps.slice(1).some((s, i) => res.steps[i].elements.some((id) => !s.elements.includes(id)))],
				['transition.run.fill', (p, res) => res.steps.slice(1).some((s, i) => s.elements.some((id) => !res.steps[i].elements.includes(id)))]
			],
			desc: 'Once the intros and outros have finished, the DOM is the one the model computes',
			transitions: true,
			nodes: ifb
				? [el('div', [], [{ t: 'if', branches: [{ test: r.bool(0.7) ? r.pick(['f', '!f']) : boolExpr(r, STATE), kids: [el('p', [trans()], leaf(r, STATE, 2))] }], alt: r.bool() ? [el('span', [trans()], [text('alt')])] : null }])]
				: [el('ul', [], [{ t: 'each', coll: 'xs', ctx: 'x', idx: null, key: 'x', kids: [el('li', [trans()], [expr('x')])], fb: null }])]
		};
	}
};

/** The requirement of a test: one of the candidates of its family that the program exercises; a
 *  candidate marked 'fallback' only when no other one is exercised; null when none is. */
function chooseReq(prog, res) {
	const holds = (p) => (typeof p === 'function' ? p(prog, res) : p);
	let ok = prog.reqs.filter(([, p, fb]) => !fb && holds(p)).map(([id]) => id);
	if (!ok.length) ok = prog.reqs.filter(([, p, fb]) => fb && holds(p)).map(([id]) => id);
	return ok.length ? rng(hash(`${prog.seed}/req`)).pick(ok) : null;
}

// ---------------------------------------------------------------------------------------------
// Steps

/** ToBoolean of a value of a state variable. */
const truthy = (v) => !!v;

function steps(r, boundary, dom, domSteps, cbVar = 'f') {
	const n = r.int(3, 5);
	const out = [];
	if (domSteps) domSteps.push(null);
	let cur = {};
	for (const [name, type] of Object.entries(VARS)) cur[name] = value(r, type);
	// a boundary whose content throws while it is created (o = null) or later
	if (boundary) cur.o = r.bool(0.3) ? null : { id: 1, t: 'ok' };
	out.push({ ...cur });
	for (let i = 1; i < n; i++) {
		const next = { ...cur };
		for (const [name, type] of Object.entries(VARS)) if (r.bool(0.6)) next[name] = value(r, type);
		// keep some items of the lists, so that keyed items are retained
		if (r.bool(0.7) && cur.xs.length)
			next.xs = [...new Set(r.shuffle([...cur.xs.slice(0, r.int(1, cur.xs.length)), ...[7, 8, 9].slice(0, r.int(0, 2))]))];
		if (r.bool(0.7) && cur.os.length) {
			const kept = cur.os.slice(0, r.int(1, cur.os.length)).map((o) => ({ id: o.id, t: r.bool() ? o.t : r.pick(WORDS) }));
			if (r.bool() && !kept.some((o) => o.id === 9)) kept.push({ id: 9, t: 'n' });
			next.os = r.shuffle(kept);
		}
		if (boundary && i === 1) next.o = r.bool() ? null : next.o;
		if (dom && r.bool(0.6)) {
			// a DOM event on a bound element: the binding writes the element's value (bind.runtime.update)
			const kind = r.pick(dom);
			const ev = kind === 'value' ? { input: 0, value: r.pick(WORDS) } : { input: 1, checked: !truthy(cur[cbVar]) };
			domSteps.push(ev);
			// the state the binding writes; the model computes it too (the `set` of its output),
			// and main() checks that both agree
			cur = kind === 'value' ? { ...cur, s: ev.value } : { ...cur, [cbVar]: ev.checked };
			out.push({ ...cur });
			continue;
		}
		if (domSteps) domSteps.push(null);
		cur = next;
		out.push({ ...cur });
	}
	return out;
}

// ---------------------------------------------------------------------------------------------
// Test files

const CANON = `function canon(nodes, strictClass, bound) {
	let out = '';
	let text = '';
	const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
	const escA = (s) => s.replace(/&/g, '&amp;').replace(/"/g, '&quot;');
	const ns = (el) => (el.namespaceURI === 'http://www.w3.org/2000/svg' ? 'svg:' : el.namespaceURI === 'http://www.w3.org/1998/Math/MathML' ? 'math:' : '');
	for (const n of nodes) {
		if (n.nodeType === 3) text += n.data;
		else if (n.nodeType === 1) {
			out += esc(text);
			text = '';
			const attrs = [];
			const input = bound && n.localName === 'input';
			for (const a of n.attributes) {
				if (input && (a.name === 'value' || a.name === 'checked')) continue;
				if (a.name === 'class') {
					const t = [...new Set(a.value.split(/\\s+/).filter(Boolean))].sort();
					if (t.length || strictClass) attrs.push(['class', t.join(' ')]);
				} else if (a.name === 'style') {
					const d = [];
					for (let i = 0; i < n.style.length; i++) {
						const p = n.style[i];
						d.push(p + ':' + n.style.getPropertyValue(p) + (n.style.getPropertyPriority(p) ? '!important' : ''));
					}
					if (d.length) attrs.push(['style', d.sort().join(';')]);
				} else attrs.push([a.name, a.value]);
			}
			if (input) attrs.push(n.type === 'checkbox' ? ['bind:checked', String(n.checked)] : ['bind:value', n.value]);
			attrs.sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
			const tag = ns(n) + n.localName;
			out += '<' + tag + attrs.map(([k, v]) => ' ' + k + '="' + escA(v) + '"').join('') + '>' + canon(n.childNodes, strictClass, bound) + '</' + tag + '>';
		}
	}
	return out + esc(text);
}`;

function testJs(prog, res) {
	const expected = res.steps.map((s) => s.html);
	const ids = res.steps.map((s) => s.elements);
	const texts = res.steps.map((s) => s.texts);
	const parts = [];
	parts.push(`// Generated by tools/gen-lean-tests.js from the Lean model of client rendering
// (formal/lean/SvelteRender, Annex D.6). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The canonical DOM of the model (formal/lean/SvelteRender/Command.lean, \`canon\`). With
 *  \`strictClass\`, a \`class\` attribute without classes is kept (attr.class.static-empty); without
 *  it (the program has \`class:\` directives), it is dropped, since whether it remains after an
 *  update is implementation-defined. With \`bound\`, the bound property of an input is written as
 *  the attribute \`bind:value\` or \`bind:checked\`, as the model writes it, and the content
 *  attributes \`value\` and \`checked\` (which server rendering outputs) are left out. */
${CANON}

/** Whether the program has no \`class:\` directive. */
const strictClass = ${prog.strictClass};

/** Whether the program has two-way bindings. */
const bound = ${!!prog.bound};

/** The DOM after mounting and after each step, as the model computes it. */
const expected = ${JSON.stringify(expected, null, '\t')};

/** The identity of each element, in document order, after each step (same identity: same node). */
const ids = ${JSON.stringify(ids)};

/** For each element, the identity of its only text run or HTML tag (null: other content). */
const texts = ${JSON.stringify(texts)};
`);
	if (prog.handlers)
		parts.push(`
/** For each step and each element, the labels of the handlers that a click on it runs, in order. */
const clicks = ${JSON.stringify(res.steps.map((s) => s.clicks))};
`);
	if (prog.head)
		parts.push(`
/** The content of svelte:head (title elements excluded) and the document title, for each step. */
const head = ${JSON.stringify(res.steps.map((s) => s.head))};
const titles = ${JSON.stringify(res.steps.map((s) => s.title))};
`);
	if (prog.bound)
		parts.push(`
/** The DOM events of the steps: null for a step whose state is assigned by the button; otherwise
 *  the index of the bound input and the value or checked state that the event carries. */
const domSteps = ${JSON.stringify(prog.domSteps)};
`);
	const checks = [];
	if (prog.handlers)
		checks.push(`			// event.delegate.path-order, event.delegate.stop, event.special.after-delegated
			for (let k = 0; k < now.length; k++) {
				const before = logs.length;
				now[k].click();
				assert.deepEqual(logs.slice(before), clicks[i][k], 'handlers of a click on element ' + k + ' at step ' + i);
			}`);
	if (prog.head)
		checks.push(`			assert.equal(canon(document.head.querySelectorAll('[data-gen]'), strictClass, bound), head[i], 'head at step ' + i);
			if (titles[i] !== null) assert.equal(document.title, titles[i], 'title at step ' + i);`);
	const settle = prog.transitions
		? `
			// let every intro and outro finish (transition.outro.wait, transition.run.fill)
			raf.tick(raf.time + 1000);
			flushSync();`
		: '';
	const act = prog.bound
		? `const dom = domSteps[i];
			if (dom) {
				const input = output.querySelectorAll('input')[dom.input];
				if ('checked' in dom) {
					input.checked = dom.checked;
					input.dispatchEvent(new window.Event('change', { bubbles: true }));
				} else {
					input.value = dom.value;
					input.dispatchEvent(new window.Event('input', { bubbles: true }));
				}
			} else button.click();`
		: 'button.click();';
	const outro = prog.transitions
		? `
			// transition.outro.wait: removed elements stay in the document until their outros finish
			const gone = els.filter((e, m) => !ids[i].includes(ids[i - 1][m]));
			for (const e of gone) assert.ok(output.contains(e), 'a removed element stays during its outro at step ' + i);${settle}
			for (const e of gone) assert.ok(!output.contains(e), 'a removed element is removed after its outro at step ' + i);`
		: '';
	parts.push(`
/** The text nodes that are children of an element. */
const textNodes = (el) => [...el.childNodes].filter((n) => n.nodeType === 3);

export default defineTest({
	spec: [${JSON.stringify(prog.req)}],
	description: ${JSON.stringify(`${prog.desc} (generated from the Lean model, seed ${prog.seed}; ${prog.modesReason})`)},
	kind: 'runtime',
	modes: ${JSON.stringify(prog.modes)},

	async test({ target, assert, flushSync, tick, raf, logs, document, window }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		const check = (i) => {
			const now = [...output.querySelectorAll('*')];
${checks.join('\n')}
		};
		flushSync();
		await tick();${settle}
		let els = [...output.querySelectorAll('*')];
		let tns = els.map(textNodes);
		assert.equal(canon(output.childNodes, strictClass, bound), expected[0]);
		check(0);
		for (let i = 1; i < expected.length; i++) {
			${act}
			flushSync();
			await tick();${outro}
			assert.equal(canon(output.childNodes, strictClass, bound), expected[i], 'step ' + i);
			const now = [...output.querySelectorAll('*')];
			assert.equal(now.length, ids[i].length, 'number of elements at step ' + i);
			for (let k = 0; k < now.length; k++) {
				const m = ids[i - 1].indexOf(ids[i][k]);
				if (m >= 0) {
					assert.equal(now[k], els[m], 'element ' + k + ' kept at step ' + i);
					if (texts[i][k] !== null && texts[i - 1][m] !== null) {
						const cur = textNodes(now[k]);
						if (texts[i][k] === texts[i - 1][m])
							assert.ok(cur.length === tns[m].length && cur.every((n, x) => n === tns[m][x]), 'text of element ' + k + ' kept at step ' + i);
						else assert.ok(cur.every((n) => !tns[m].includes(n)), 'text of element ' + k + ' replaced at step ' + i);
					}
				} else assert.ok(!els.includes(now[k]), 'element ' + k + ' created at step ' + i);
			}
			check(i);
			els = now;
			tns = els.map(textNodes);
		}
	}
});
`);
	return parts.join('');
}

function mainSvelte(prog) {
	const lines = ['<script>'];
	if (prog.child) lines.push(`\timport Child from './Child.svelte';`);
	for (const [name] of Object.entries(VARS)) lines.push(`\tlet ${name} = $state(${lit(prog.steps[0][name])});`);
	if (prog.handlers) {
		lines.push('\t// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)');
		lines.push('\tconst H = (label, stop) => (e) => {');
		lines.push('\t\tconsole.log(label);');
		lines.push('\t\tif (stop) e.stopPropagation();');
		lines.push('\t};');
	}
	if (prog.transitions) lines.push("\tconst fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });");
	lines.push('\tconst steps = [');
	for (let i = 1; i < prog.steps.length; i++) {
		if (prog.domSteps?.[i]) continue;
		const assigns = Object.keys(VARS)
			.filter((k) => JSON.stringify(prog.steps[i][k]) !== JSON.stringify(prog.steps[i - 1][k]))
			.map((k) => `${k} = ${lit(prog.steps[i][k])};`);
		lines.push(`\t\t() => {${assigns.length ? ' ' + assigns.join(' ') + ' ' : ''}},`);
	}
	lines.push('\t];');
	lines.push('\tlet step = 0;');
	lines.push('</script>');
	lines.push('');
	if (prog.specials) lines.push(src(prog.specials));
	lines.push(`<output>${src(prog.nodes)}</output>`);
	lines.push('<button onclick={() => steps[step++]()}>next</button>');
	return lines.join('\n') + '\n';
}

/** The values of a step as the model's root scope: only the variables whose value changes keep
 *  their identity in the reference (an unchanged variable is not reassigned). */
function modelSteps(prog) {
	return prog.steps.map((st, i) => {
		const d = prog.domSteps?.[i];
		// a DOM event on bound element d.input: the model computes the state the binding writes
		if (d) return { event: 'checked' in d ? { bound: d.input, checked: d.checked } : { bound: d.input, value: d.value } };
		return Object.entries(st).map(([k, v]) => [k, lit(v)]);
	});
}

// ---------------------------------------------------------------------------------------------
// Main

function build() {
	const progs = [];
	const seed = Number(args.seed);
	for (const [fam, make] of Object.entries(families)) {
		for (let i = 0; i < PER_FAMILY; i++) {
			const pseed = hash(`${seed}/${fam}/${i}`);
			const r = rng(pseed);
			const prog = make(r);
			prog.family = fam;
			prog.seed = `${seed}/${fam}/${i}`;
			prog.name = `${fam.replace(/[A-Z]/g, (c) => '-' + c.toLowerCase())}-${String(i).padStart(3, '0')}`;
			if (prog.dom) prog.domSteps = [];
			prog.steps = steps(r, !!prog.boundary, prog.dom, prog.domSteps, prog.cbVar);
			if (prog.adjust) prog.adjust(prog.steps, r, prog.domSteps);
			prog.strictClass = !/"kind":"class_"/.test(JSON.stringify(ast(prog.nodes)));
			const initialFails = prog.boundary && prog.steps[0].o === null;
			const clientOnly = initialFails
				? 'the server output is not modelled, and a boundary that fails during server rendering is not, so only the client mode runs'
				: prog.clientOnly?.(prog.steps);
			prog.modes = clientOnly ? ['client'] : ['client', 'hydrate'];
			prog.modesReason = clientOnly || 'the server output is not modelled, so only the client and hydrate modes run';
			progs.push(prog);
		}
	}
	return progs;
}

function runModel(progs) {
	const input = progs.map((p) => ({
		main: 'Main',
		components: [
			{ name: 'Main', props: [], fragment: ast([...(p.specials ?? []), ...p.nodes]) },
			...(p.child ? [{ name: 'Child', props: p.child.props, fragment: ast(p.child.nodes) }] : [])
		],
		steps: modelSteps(p)
	}));
	const parts = args.model.split(' ');
	const out = execFileSync(parts[0], [...parts.slice(1), 'render'], {
		cwd: LEAN,
		input: JSON.stringify(input),
		maxBuffer: 1 << 28
	}).toString();
	return JSON.parse(out);
}

function main() {
	const progs = build();
	const results = runModel(progs);
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-tests-')) : args.out;
	if (!args.check) fs.rmSync(outDir, { recursive: true, force: true });
	fs.mkdirSync(outDir, { recursive: true });
	let written = 0;
	const skipped = [];
	for (let i = 0; i < progs.length; i++) {
		const prog = progs[i];
		const res = results[i];
		if (res.error || res.steps.some((s) => s.error)) {
			skipped.push(`${prog.name}: ${JSON.stringify(res.error ?? res.steps.find((s) => s.error).error)}`);
			continue;
		}
		// Theorem update_view: the operational result is the denotational one (until a boundary fails)
		prog.req = chooseReq(prog, res);
		if (!prog.req) {
			skipped.push(`${prog.name}: the program exercises none of the requirements of its family`);
			continue;
		}
		// the state after a DOM event is the one the model's binding wrote (bind.runtime.update)
		for (let j = 1; j < prog.steps.length; j++) {
			const d = prog.domSteps?.[j];
			if (!d) continue;
			const [name, val] = res.steps[j].set;
			const expected = { ...prog.steps[j - 1], [name]: 'checked' in d ? d.checked : d.value };
			if (JSON.stringify(expected) !== JSON.stringify(prog.steps[j]) || val !== String(expected[name]))
				throw new Error(`${prog.name}: the state after the DOM event of step ${j} differs from the model's ${JSON.stringify(res.steps[j].set)}`);
		}
		if (!prog.strictClass && res.steps.some((s) => s.html.includes('class=""')))
			throw new Error(`${prog.name}: an empty class attribute in a program with class: directives`);
		let failed = false;
		for (const s of res.steps) {
			if (prog.boundary && s.html.includes('<b>failed</b>')) failed = true;
			if (!failed && s.html !== s.rendered) throw new Error(`${prog.name}: update and render disagree: ${s.html} / ${JSON.stringify(s.rendered)}`);
		}
		const dir = path.join(outDir, prog.name);
		fs.mkdirSync(dir, { recursive: true });
		fs.writeFileSync(path.join(dir, 'main.svelte'), mainSvelte(prog));
		if (prog.child) fs.writeFileSync(path.join(dir, 'Child.svelte'), prog.child.src + src(prog.child.nodes) + '\n');
		fs.writeFileSync(path.join(dir, 'test.js'), testJs(prog, res));
		written++;
	}
	console.log(`${written} tests written to ${path.relative(ROOT, outDir)}${skipped.length ? `, ${skipped.length} programs skipped:` : ''}`);
	for (const s of skipped) console.log('  ' + s);
	if (args.check) {
		const diff = (a, b) => {
			try {
				execFileSync('diff', ['-r', a, b], { stdio: 'pipe' });
				return '';
			} catch (e) {
				return e.stdout.toString();
			}
		};
		const d = diff(outDir, args.out);
		fs.rmSync(outDir, { recursive: true, force: true });
		if (d) {
			console.log(d.slice(0, 4000));
			process.exit(1);
		}
		console.log('up to date');
	}
}

main();
