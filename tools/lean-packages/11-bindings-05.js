#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-11-bindings-05) for `bind:value`, `bind:checked`,
 * `bind:group`, `bind:files` and the content bindings on elements with separate attributes, properties, type
 * and children, mounted and hydrated, from the Lean model (formal/lean/SvelteRender/Pkg11Bindings05*.lean,
 * `svelte-model bindings-page`, whose definitions the theorems of the package are about).
 *
 * A case is a page: variables, elements bound to them, the changes that the user makes before hydration
 * (`pre`), and steps: assignments, edits of the user with their events, `flush` and `tick`. The test
 * compares the variables and the elements after the mount and after each step with the states of the model.
 * For the inputs of `spy`, it also counts the writes of the value property after the first step.
 * The `defect-*` tests are expected failures of the reference.
 *
 * Usage: node tools/lean-packages/11-bindings-05.js [--check]
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '11-bindings-05';
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();

/* ---------- values, in the JSON form of the model ---------- */

const UNDEF = { undefined: true };
let ids = 0;
/** @param {any[]} items */
const arr = (...items) => ({ arr: ++ids, items });
/** An object with own methods; `prim`: a `Symbol.toPrimitive` method that returns the preferred type. @param {any} o */
const obj = (o) => ({ obj: ++ids, ...o });

/** The JavaScript source of a value. @param {any} v @returns {string} */
function js(v) {
	if (v === null || typeof v !== 'object') return JSON.stringify(v);
	if (v.undefined) return 'undefined';
	if (v.items) return `[${v.items.map(js).join(', ')}]`;
	if (v.files) return `fileList(${v.length})`;
	const method = (/** @type {string} */ k) => (Object.hasOwn(v, k) ? [`${k}: () => ${v[k] === 'object' ? '({})' : JSON.stringify(v[k])}`] : []);
	return `{ ${[`id: ${v.obj}`, ...method('valueOf'), ...method('toString'), ...(v.prim ? ['[Symbol.toPrimitive]: (hint) => hint'] : [])].join(', ')} }`;
}
/** The model reads `{"object": true}` as "returns an object". @param {any} v @returns {any} */
const lean = (v) => (v && typeof v === 'object' && v.valueOf === 'object' ? { ...v, valueOf: true } : v);

/* ---------- templates ---------- */

/** @param {any} e @returns {string} */
const expr = (e) =>
	'var' in e ? `v${e.var}` : 'lit' in e ? js(e.lit) : 'cat' in e ? e.cat.map((/** @type {any} */ x) => ('lit' in x ? js(x.lit) : `String(${expr(x)})`)).join(' + ') : `${expr(e.eq[0])} === ${expr(e.eq[1])}`;
/** @param {any[]} kids @returns {string} */
const markup = (kids) =>
	kids.map((k) => {
		if (typeof k === 'string') return k;
		if (k.expr) return `{${expr(k.expr)}}`;
		if (k.tag) return `<${k.tag}${(k.attrs ?? []).map((/** @type {any} */ [n, e]) => ` ${n}={${expr(e)}}`).join('')}>${markup(k.kids ?? [])}</${k.tag}>`;
		if (k.if) return `{#if ${expr(k.if)}}${markup(k.then)}{:else}${markup(k.else ?? [])}{/if}`;
		if (k.key) return `{#key ${expr(k.key)}}${markup(k.kids)}{/key}`;
		return `{#each ${expr(k.each)} as _}${markup(k.kids)}{/each}`;
	}).join('');

/**
 * An element: `kind`, `var` (the bound variable), `type`, `group` and `gv` for `bind:group`, `defaultValue`,
 * `name`, `contenteditable` (true: without a value), `kids`.
 * @typedef {Record<string, any>} El
 */
/** @param {El} e */
function element(e) {
	const bound = `{v${e.var}}`;
	const kids = markup(e.kids ?? []);
	const ce = e.contenteditable === undefined ? '' : e.contenteditable === true ? ' contenteditable' : ` contenteditable="${e.contenteditable}"`;
	if (e.kind === 'plain') return `<div class="e"${ce}>${kids}</div>`;
	if (/inner|text/.test(e.kind)) return `<div class="e"${ce} bind:${e.kind}=${bound}>${kids}</div>`;
	if (e.type === 'textarea') return `<textarea class="e" bind:value=${bound}>${kids}</textarea>`;
	const value = 'gv' in e && e.gv !== UNDEF ? (typeof e.gv === 'string' ? ` value="${e.gv}"` : ` value={${js(e.gv)}}`) : '';
	return `<input class="e" type="${e.type}"${e.name ? ` name="${e.name}"` : ''}${value}${'defaultValue' in e ? ` defaultValue="${e.defaultValue}"` : ''} bind:${e.kind}=${bound} />`;
}
/** @param {El} e the element for the model */
const forModel = (e) => ({
	...e,
	gv: 'gv' in e ? lean(e.gv) : UNDEF,
	defaults: 'defaultValue' in e,
	attrs: [...(e.name ? [['name', e.name]] : []), ...('gv' in e && e.gv !== UNDEF ? [['value', String(e.gv)]] : []), ...('defaultValue' in e ? [['value', e.defaultValue]] : [])]
});

/* ---------- edits and steps ---------- */

/** @param {any} n @returns {string} */
const html = (n) => (typeof n === 'string' ? n : `<${n.tag}>${(n.kids ?? []).map(html).join('')}</${n.tag}>`);

/** The statement of an edit, without its event. @param {any} x @param {string} els */
function editSource(x, els) {
	const e = `${els}[${x.el}]`;
	if ('value' in x) return `setValue(${e}, ${JSON.stringify(x.value)});`;
	if ('partial' in x) return `setValue(${e}, ''); // as while ${JSON.stringify(x.partial)} is typed`;
	if ('checked' in x) return `${e}.checked = ${x.checked};`;
	if ('choose' in x) return `choose(${e}, ${js(x.choose)});`;
	if ('content' in x) return `${e}.innerHTML = ${JSON.stringify(x.content.map(html).join(''))};`;
	return `${e}.type = ${JSON.stringify(x.type)};`;
}
/** @param {any} s */
function stepSource(s) {
	if (s === 'flush') return 'flushSync();';
	if (s === 'tick') return 'await tick();';
	if ('assign' in s) return `instance.set(${s.assign}, ${js(s.to)});`;
	if (s.silent) return editSource(s, 'els');
	return `${editSource(s, 'els').replace(/ \/\/.*/, '')} els[${s.el}].dispatchEvent(new window.Event('${'checked' in s || 'choose' in s ? 'change' : 'input'}', { bubbles: true }));`;
}

const SET_VALUE = `const setValue = (e, s) => Object.getOwnPropertyDescriptor(Object.getPrototypeOf(e), 'value').set.call(e, s);`;
const FILE_LIST = `const fileList = (length) => ({ length, isFileList: true });
// jsdom has no way to make a FileList with files: the property of this input accepts only lists of the test
const choose = (e, files) => Object.defineProperty(e, 'files', {
	configurable: true,
	get: () => files,
	set: (v) => { if (v?.isFileList) files = v; }
});`;

const SHOW = `const show = (v) =>
	v === undefined ? { undefined: true }
	: Array.isArray(v) ? v.map(show)
	: v === null || typeof v !== 'object' ? v
	: 'id' in v ? { obj: v.id }
	: { files: v.length };`;

/** What a test compares for an element. @param {El} e @param {any} m the element of the model @param {string} mode @param {boolean} settled */
function fields(e, m, mode, settled) {
	if (e.kind === 'files') return { files: m.files.files };
	if (e.kind === 'plain' || /inner|text/.test(e.kind)) return { html: m.html };
	if (e.type === 'textarea') return { value: m.value, ...(mode === 'client' ? { dflt: m.dflt } : {}) };
	const attr = settled ? { attr: m.valueAttr } : {};
	if (e.kind === 'value') return { value: m.value, ...attr, ...(settled ? { dflt: m.dflt } : {}) };
	return { value: m.value, checked: m.checked, ...attr, ...(settled ? { dfltChecked: m.dfltChecked } : {}) };
}

/**
 * @typedef {{ vars: any[], els: El[], pre?: any[], steps?: any[], spy?: number[], dev?: boolean, parse?: any[], modes?: string[], innerText?: boolean }} Case
 * @param {string} name @param {string[]} spec @param {string} description @param {Case} c
 */
function test(name, spec, description, c) {
	const modes = c.modes ?? (c.pre ? ['hydrate'] : ['client', 'hydrate']);
	/** @type {Record<string, any>} */
	const expected = {};
	/** @type {string | undefined} */
	let code;
	/** @type {any[]} */
	let steps = [];
	let compared = 0;
	for (const mode of modes) {
		steps = [...(modes.includes('hydrate') ? ['tick'] : []), ...(c.steps ?? [])];
		const input = {
			dev: !!c.dev, hydrate: mode === 'hydrate', vars: c.vars.map(lean), parse: c.parse ?? [], els: c.els.map(forModel), pre: c.pre ?? [],
			steps: steps.map((s) => (s.to ? { ...s, to: lean(s.to) } : s))
		};
		const out = JSON.parse(execFileSync(BIN, ['bindings-page'], { input: JSON.stringify(input), encoding: 'utf8' }));
		/** @type {any[]} */
		const states = out.states;
		const stop = states.findIndex((s) => s.error);
		code = states.find((s) => s.error)?.error ?? states.find((s) => s.rejected.length)?.rejected[0];
		compared = stop < 0 ? states.length : stop;
		if (stop >= 0) steps = steps.slice(0, stop);
		expected[mode] = states.slice(0, compared).map((s, k) => ({
			vars: s.vars,
			els: s.els.map((/** @type {any} */ m, /** @type {number} */ i) => ({
				...fields(c.els[i], m, mode, mode === 'client' || k > 0),
				...(c.spy?.includes(i) && k > 0 ? { writes: m.writes - states[1].els[i].writes } : {})
			}))
		}));
	}
	const same = modes.length === 1 || JSON.stringify(expected.client) === JSON.stringify(expected.hydrate);
	const row = (/** @type {any} */ s) => JSON.stringify(s);
	const table = (/** @type {any[]} */ l) => `[\n${l.map((s) => `\t${row(s)}`).join(',\n')}\n]`;

	files.set(`${name}/main.svelte`, `<script>
${c.innerText ? "\timport './setup.js';\n" : ''}${c.pre ? "\timport User from './User.svelte';\n" : ''}${c.vars.map((v, i) => `\tlet v${i} = $state.raw(${js(v)});`).join('\n')}

	export const get = () => [${c.vars.map((_, i) => `v${i}`).join(', ')}];
	export function set(i, v) {
${c.vars.map((_, i) => `\t\tif (i === ${i}) v${i} = v;`).join('\n')}
	}
</script>

${c.pre ? '<User />\n' : ''}${c.els.map(element).join('\n')}
`);
	if (c.pre)
		files.set(`${name}/User.svelte`, `<script>
	// the changes that the user makes after the server output has been parsed and before hydration
	${SET_VALUE}
	${FILE_LIST.replaceAll('\n', '\n\t')}
	const els = document.querySelectorAll('main .e');
	if (els.length > 0) {
${c.pre.map((x) => `\t\t${editSource(x, 'els')}`).join('\n')}
	}
</script>
`);
	if (c.innerText)
		files.set(`${name}/setup.js`, `// jsdom does not implement innerText. For this test only, approximate it with textContent; the test removes it.
const proto = typeof HTMLElement === 'undefined' ? null : HTMLElement.prototype;
if (proto && !Object.getOwnPropertyDescriptor(proto, 'innerText')) {
	Object.defineProperty(proto, 'innerText', {
		configurable: true,
		get: function innerTextApproximation() {
			return this.textContent;
		},
		set(v) {
			this.textContent = v;
		}
	});
}
`);

	const usesFiles = c.els.some((e) => e.kind === 'files');
	const kinds = new Set(c.els.map((e) => (e.kind === 'plain' || /inner|text/.test(e.kind) ? 'content' : e.kind === 'files' ? 'files' : e.type === 'textarea' ? 'textarea' : 'input')));
	const read = [
		...(kinds.has('content') ? ["if ('html' in want) out.html = e.innerHTML.replace(/<!--.*?-->/g, '');"] : []),
		...(kinds.has('files') ? ["if ('files' in want) out.files = e.files.length;"] : []),
		...(kinds.has('input') || kinds.has('textarea') ? ["if ('value' in want) out.value = e.value;"] : []),
		...(kinds.has('input') ? ["if ('checked' in want) out.checked = e.checked;", "if ('attr' in want) out.attr = e.getAttribute('value');", "if ('dfltChecked' in want) out.dfltChecked = e.defaultChecked;"] : []),
		...(kinds.has('input') || kinds.has('textarea') ? ["if ('dflt' in want) out.dflt = e.defaultValue;"] : []),
		...(c.spy ? ["if ('writes' in want) out.writes = writes[i];"] : [])
	];
	const usesValue = steps.some((s) => typeof s === 'object' && ('value' in s || 'partial' in s)) || c.spy;
	const spy = c.spy
		? `\t\t// counts the writes of the value property by the runtime\n\t\tconst writes = {};\n\t\tconst spy = () => {\n\t\t\tfor (const i of [${c.spy.join(', ')}]) {\n\t\t\t\twrites[i] = 0;\n\t\t\t\tconst { get } = Object.getOwnPropertyDescriptor(Object.getPrototypeOf(els[i]), 'value');\n\t\t\t\tObject.defineProperty(els[i], 'value', { configurable: true, get, set: (s) => { writes[i] += 1; setValue(els[i], s); } });\n\t\t\t}\n\t\t};\n`
		: '';
	const body = compared === 0 ? '' : `
	async test({ target, assert, flushSync, tick, instance${same ? '' : ', mode'} }) {
		const els = target.querySelectorAll('.e');
${spy}		const compare = (k, label) => {
			const want = expected${same ? '' : '[mode]'}[k];
			const got = {
				vars: instance.get().map(show),
				els: want.els.map((want, i) => {
					const e = els[i];
					const out = {};
${read.map((l) => `\t\t\t\t\t${l}`).join('\n')}
					return out;
				})
			};
			assert.deepEqual(got, want, \`\${label}: \${JSON.stringify(got)} instead of \${JSON.stringify(want)}\`);
		};
		${c.innerText ? 'try {\n\t\t' : ''}${same && modes[0] === 'client' ? "compare(0, 'mount');" : modes.length === 1 && modes[0] === 'client' ? "compare(0, 'mount');" : modes.length === 1 ? '// the microtasks of hydration may already have run: compared after the tick' : "if (mode === 'client') compare(0, 'mount');"}
${steps.map((s, k) => `\t\t${stepSource(s)}${c.spy && k === 0 ? '\n\t\tspy();' : ''}${k + 1 < compared ? `\n\t\tcompare(${k + 1}, ${JSON.stringify(`${k + 1}: ${typeof s === 'string' ? s : 'assign' in s ? `v${s.assign} = ${js(s.to)}` : `${s.silent ? 'change' : 'event'} on ${s.el}`}`)});` : ''}`).join('\n')}${c.innerText ? "\n\t\t} finally {\n\t\t\tif (Object.getOwnPropertyDescriptor(HTMLElement.prototype, 'innerText')?.get?.name === 'innerTextApproximation') delete HTMLElement.prototype.innerText;\n\t\t}" : ''}
	}
`;
	const usesShow = compared > 0;
	files.set(`${name}/test.js`, `// Generated by tools/lean-packages/${KEY}.js from the Lean model of bound elements
// (formal/lean/SvelteRender/Pkg11Bindings05*.lean, Annex D, \`bindings-page\`). Do not edit: regenerate.
import { defineTest } from '#harness';

${usesShow ? `${usesValue ? `${SET_VALUE}\n` : ''}${usesFiles ? `${FILE_LIST}\n` : ''}${SHOW}

// the state of the model after the mount and after each step
const expected = ${same ? table(expected[modes[0]]) : `{\n\tclient: ${table(expected.client).replaceAll('\n', '\n\t')},\n\thydrate: ${table(expected.hydrate).replaceAll('\n', '\n\t')}\n}`};

` : ''}export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${JSON.stringify(modes)}${c.dev ? ',\n\tcompileOptions: { dev: true }' : ''}${code ? `,\n\truntimeError: ${JSON.stringify(code)}` : ''}${body ? `,\n${body.replace(/^\n/, '\n')}` : '\n'}});
`);
}

/* ---------- cases ---------- */

const assign = (/** @type {number} */ b, /** @type {any} */ to) => ({ assign: b, to });
const v = (/** @type {number} */ n) => ({ var: n });
const e = (/** @type {number} */ n) => ({ expr: { var: n } });

test('text', ['bind.value.property', 'bind.value.textarea'],
	'text inputs and textareas show the String of the bound value without a value attribute, also for objects (toString before valueOf), and assign what is typed; a textarea keeps line breaks and replaces its children',
	{
		vars: ['a', 'b'],
		els: [
			{ kind: 'value', type: 'text', var: 0 },
			{ kind: 'value', type: 'textarea', var: 0, kids: ['child'] },
			{ kind: 'value', type: 'search', var: 1, defaultValue: 'dflt' },
			{ kind: 'value', type: 'textarea', var: 1 }
		],
		steps: [
			assign(0, 5), 'flush', assign(0, obj({ valueOf: 1, toString: 's' })), 'flush', assign(0, 'x\r\ny'), 'flush',
			{ el: 1, value: 'p\nq' }, 'tick', { el: 0, value: 'typed' }, 'flush', assign(0, null), 'flush', { el: 3, value: '' }, 'tick',
			assign(1, UNDEF), assign(0, true), 'tick', { el: 2, value: 'last' }, assign(1, 'other'), 'tick'
		]
	});

test('number', ['bind.value.number', 'bind.value.property'],
	'number and range inputs assign a number, or null for the empty String, and are not written when they show the bound number in another form; the type at the time of the event decides',
	{
		vars: [5, 7, 'a'],
		els: [{ kind: 'value', type: 'number', var: 0 }, { kind: 'value', type: 'range', var: 1 }, { kind: 'value', type: 'text', var: 2 }],
		spy: [0, 1],
		steps: [
			'tick', { el: 0, value: '007' }, 'tick', assign(0, 8), 'flush', { el: 0, value: '' }, 'tick', { el: 0, value: '0' }, 'tick',
			assign(0, 'abc'), 'flush', { el: 0, value: '-3' }, 'tick', { el: 1, value: '40' }, 'tick', assign(1, 200), 'flush', { el: 1, value: '' }, 'tick',
			{ el: 2, value: '12' }, 'tick', { el: 2, type: 'number', silent: true }, { el: 2, value: '34' }, 'tick', { el: 2, value: '' }, 'tick'
		]
	});

test('default-value', ['bind.value.default-value', 'bind.value.textarea'],
	'a bound value that is undefined or null takes the value that the input or textarea shows, converted; any other bound value, also a falsy one, replaces it',
	{
		modes: ['client'],
		vars: [UNDEF, null, UNDEF, null, 'v', '', UNDEF, null, 'w', '', UNDEF, 0],
		els: [
			{ kind: 'value', type: 'text', var: 0, defaultValue: '7' },
			{ kind: 'value', type: 'number', var: 1, defaultValue: '7' },
			{ kind: 'value', type: 'range', var: 2 },
			{ kind: 'value', type: 'number', var: 3, defaultValue: 'abc' },
			{ kind: 'value', type: 'text', var: 4, defaultValue: '7' },
			{ kind: 'value', type: 'text', var: 5, defaultValue: '7' },
			{ kind: 'value', type: 'textarea', var: 6, kids: ['one\n two'] },
			{ kind: 'value', type: 'textarea', var: 7, kids: ['3'] },
			{ kind: 'value', type: 'textarea', var: 8, kids: ['child'] },
			{ kind: 'value', type: 'textarea', var: 9, kids: ['child'] },
			{ kind: 'value', type: 'textarea', var: 10 },
			{ kind: 'value', type: 'number', var: 11, defaultValue: '7' }
		],
		steps: ['tick', assign(0, null), assign(6, null), 'flush']
	});

test('date', ['bind.value.date-partial'],
	'the binding effect does not write a date input that shows no date for a falsy bound value, so that a partially typed date is kept; other values are written',
	{
		vars: ['2020-01-01'],
		els: [{ kind: 'value', type: 'date', var: 0 }],
		spy: [0],
		steps: [
			'tick', { el: 0, partial: '02' }, 'tick', assign(0, null), 'flush', assign(0, UNDEF), 'flush', assign(0, false), 'flush', assign(0, ''), 'tick',
			assign(0, '2021-02-03'), 'flush', assign(0, null), 'flush', assign(0, 0), 'flush'
		]
	});

const box = { kind: 'value', type: 'checkbox', var: 0 };
test('checkbox-effect', ['bind.value.checkbox'],
	'in development, the binding effect of bind:value throws when the input is a checkbox', { vars: ['a'], els: [box], dev: true, modes: ['client'] });
test('checkbox-update', ['bind.value.checkbox'],
	'in development, the binding effect of bind:value throws when it runs after the input has become a checkbox',
	{ vars: ['a'], els: [{ ...box, type: 'text' }], dev: true, modes: ['client'], steps: [{ el: 0, type: 'checkbox', silent: true }, 'flush', assign(0, 'b'), 'flush'] });
test('checkbox-event', ['bind.value.checkbox'],
	'in development, an input event throws and assigns nothing when the input has become a checkbox',
	{ vars: ['a'], els: [{ ...box, type: 'text' }], dev: true, modes: ['client'], steps: [{ el: 0, type: 'checkbox' }, 'flush'] });
test('checkbox-production', ['bind.value.checkbox'],
	'outside development, bind:value on a checkbox throws nothing: it writes the value property, which HTML reflects in the attribute, as for a hidden input',
	{
		vars: ['a', 'h'], els: [box, { kind: 'value', type: 'hidden', var: 1 }],
		steps: [assign(0, 'b'), assign(1, 2), 'flush', assign(0, null), assign(1, null), 'flush']
	});

test('content-set', ['bind.content.set'],
	'content bindings set the String of value + "" (valueOf before toString, no preferred type) when it differs from the content: as text for textContent and as HTML for innerHTML',
	{
		vars: ['a <i>', 'x <b>y</b>'],
		parse: [['x <b>y</b>', ['x ', { tag: 'b', kids: ['y'] }]], ['a &lt; <i>c</i>', ['a < ', { tag: 'i', kids: ['c'] }]]],
		els: [
			{ kind: 'textContent', var: 0, contenteditable: true, kids: ['child ', { tag: 'u', kids: ['u'] }] },
			{ kind: 'innerHTML', var: 1, contenteditable: 'true', kids: ['child'] }
		],
		steps: [
			assign(0, obj({ valueOf: 1, toString: 's' })), assign(1, obj({ valueOf: 'v', toString: 's' })), 'flush',
			assign(0, obj({ prim: true })), assign(1, obj({ valueOf: 'object', toString: 's' })), 'flush',
			{ el: 0, content: ['p', { tag: 'b', kids: ['q'] }] }, 'flush', assign(0, 0), assign(1, 'a &lt; <i>c</i>'), 'flush',
			assign(0, arr(1, null, 'z')), assign(1, false), 'flush', assign(0, ''), assign(1, ''), 'flush'
		]
	});
test('content-inner-text', ['bind.content.set', 'bind.content.nullish', 'bind.content.children-static'],
	'bind:innerText sets the String of value + "" as text and takes the content for a nullish value; the text of expression tags in the content stays as it was',
	{
		modes: ['client'], innerText: true,
		vars: ['a <i>', UNDEF, 1],
		els: [{ kind: 'innerText', var: 0, contenteditable: true }, { kind: 'innerText', var: 1, contenteditable: true, kids: ['b ', e(2), { tag: 'i', attrs: [['title', v(2)]], kids: ['c', e(2)] }] }],
		steps: [assign(2, 2), 'flush', assign(0, obj({ valueOf: 1, toString: 's' })), 'flush', assign(0, null), assign(1, '&amp;'), 'flush']
	});
test('content-nullish', ['bind.content.nullish'],
	'an undefined or null bound value leaves the content of the element and becomes the value of the property, at the setup and later',
	{
		vars: [UNDEF, null, 'c', 1],
		els: [
			{ kind: 'textContent', var: 0, contenteditable: true, kids: ['a', { tag: 'b', kids: ['b', e(3)] }] },
			{ kind: 'innerHTML', var: 1, contenteditable: true, kids: ['a & ', { tag: 'b', kids: ['b'] }] },
			{ kind: 'textContent', var: 2, contenteditable: true }
		],
		steps: [assign(0, null), 'flush', assign(2, UNDEF), assign(1, null), 'flush', { el: 0, content: [{ tag: 'i', kids: ['edited'] }] }, assign(0, UNDEF), 'flush', assign(0, 'end'), assign(1, null), assign(1, 0), 'flush']
	});

{
	/** @param {string} name */
	const kids = (name) => [
		`${name} `, e(0), { tag: 'b', attrs: [['title', v(0)]], kids: [e(0), { tag: 'i', kids: ['n=', e(0)] }] },
		{ if: { eq: [v(1), { lit: 'yes' }] }, then: ['[then ', e(0), ']'], else: ['[else ', { tag: 'u', attrs: [['title', { cat: [{ lit: 't' }, v(0)] }]], kids: [e(0)] }, ']'] },
		{ key: v(2), kids: [{ tag: 's', kids: [e(0)] }] },
		{ each: v(3), kids: [{ tag: 'q', kids: [e(0)] }] }
	];
	test('content-children', ['bind.content.children-static'],
		'the text of the expression tags in an element with a content binding stays as it was when its node was created, in nested elements and blocks; attributes and blocks are updated and new branches show the current value; without a content binding the text is updated',
		{
			vars: [1, 'yes', 'k', arr(0), UNDEF, UNDEF, UNDEF],
			els: [
				{ kind: 'textContent', var: 4, contenteditable: true, kids: kids('valueless') },
				{ kind: 'textContent', var: 5, contenteditable: 'true', kids: kids('true') },
				{ kind: 'plain', contenteditable: true, kids: kids('unbound') },
				{ kind: 'innerHTML', var: 6, contenteditable: true, kids: ['html ', e(0), { tag: 'b', attrs: [['title', v(0)]], kids: ['n=', e(0)] }] }
			],
			steps: [
				assign(0, 2), 'flush', assign(1, 'no'), 'flush', assign(0, 3), 'flush', assign(2, 'l'), assign(3, arr(0, 1)), assign(0, 4), 'flush',
				assign(1, 'yes'), assign(3, arr()), 'flush', assign(0, 5), 'flush', assign(4, 'replaced'), 'flush', assign(0, 6), assign(1, 'no'), 'flush'
			]
		});
}

test('hydrate-input', ['bind.hydrate.user-input', 'bind.hydrate.remove-defaults'],
	'what the user changed in a server-rendered input or textarea before hydration is kept and assigned, converted; inputs that were not changed keep their value; the value and checked attributes of the server are removed, but not those of defaultValue',
	{
		vars: ['a', 5, 30, '2020-01-01', 'long', false, true, 'same', 6, true, UNDEF, 'd', 'c'],
		els: [
			{ kind: 'value', type: 'text', var: 0 },
			{ kind: 'value', type: 'number', var: 1 },
			{ kind: 'value', type: 'range', var: 2 },
			{ kind: 'value', type: 'date', var: 3 },
			{ kind: 'value', type: 'textarea', var: 4, kids: ['child'] },
			{ kind: 'checked', type: 'checkbox', var: 5 },
			{ kind: 'checked', type: 'checkbox', var: 6 },
			{ kind: 'value', type: 'text', var: 7 },
			{ kind: 'value', type: 'number', var: 8 },
			{ kind: 'checked', type: 'checkbox', var: 9 },
			{ kind: 'value', type: 'text', var: 10 },
			{ kind: 'value', type: 'textarea', var: 12, kids: ['child'] }
		],
		pre: [
			{ el: 0, value: '' }, { el: 1, value: '' }, { el: 2, value: '31' }, { el: 3, value: '2021-01-01' }, { el: 4, value: 'typed' },
			{ el: 5, checked: true }, { el: 6, checked: false }, { el: 10, value: 'typed' }
		],
		steps: [assign(0, 'x'), assign(1, 1), assign(5, false), assign(7, 'y'), assign(9, 0), 'flush']
	});

test('hydrate-group', ['bind.hydrate.group', 'bind.hydrate.remove-defaults'],
	'members of a group that the user changed before hydration are kept; at the next microtask a checkbox group gets the array of the checked members and a radio group the group value of the first checked member; a member that the user did not change shows the bound value, also where the server rendered something else (no value attribute, an empty String as bound value)',
	{
		vars: [arr('a', 2), 'a', 'b', arr('a'), 'b', 'c', arr(UNDEF), ''],
		els: [
			...['a', 'b', 2].map((gv) => ({ kind: 'group', type: 'checkbox', group: 0, var: 0, gv })),
			...['a', 'b', 'c'].map((gv) => ({ kind: 'group', type: 'radio', name: 'r', group: 1, var: 1, gv })),
			...['a', 'b'].map((gv) => ({ kind: 'group', type: 'radio', group: 2, var: 2, gv })),
			...['a', 'b'].map((gv) => ({ kind: 'group', type: 'checkbox', group: 3, var: 3, gv })),
			...['a', 'b'].map((gv) => ({ kind: 'group', type: 'radio', group: 4, var: 4, gv })),
			...['c', 'd'].map((gv) => ({ kind: 'group', type: 'radio', name: 's', group: 5, var: 5, gv })),
			{ kind: 'group', type: 'checkbox', group: 6, var: 6, gv: UNDEF },
			{ kind: 'group', type: 'checkbox', group: 7, var: 7, gv: '' }
		],
		pre: [{ el: 1, checked: true }, { el: 2, checked: false }, { el: 4, checked: true }, { el: 7, checked: false }, { el: 10, checked: true }],
		steps: [assign(0, arr('b')), assign(1, 'c'), 'flush']
	});

test('hydrate-files', ['bind.hydrate.files'],
	'the files that the input has when it is hydrated are assigned, whatever the bound value is',
	{
		vars: [UNDEF, null],
		els: [{ kind: 'files', type: 'file', var: 0 }, { kind: 'files', type: 'file', var: 1 }],
		pre: [{ el: 0, choose: { files: 1, length: 2 } }, { el: 1, choose: { files: 2, length: 1 } }],
		steps: [assign(0, { files: 3, length: 3 }), 'flush']
	});

test('defect-hydrate-textarea', ['bind.hydrate.textarea-children'],
	'after hydration a textarea with an undefined or null bound value has the children that the server rendered as its value, and the binding assigns it, as after a client mount',
	{
		vars: [UNDEF, null],
		els: [{ kind: 'value', type: 'textarea', var: 0, kids: ['child'] }, { kind: 'value', type: 'textarea', var: 1, kids: ['3'] }],
		modes: ['hydrate']
	});
test('defect-hydrate-group', ['bind.hydrate.group'],
	'the array that hydration derives from the DOM for a checkbox that the user unchecked is that of a change event: the group value of that checkbox is left out, and no other',
	{
		vars: [arr('a'), arr('b', UNDEF)],
		els: [
			...['a', 'a'].map((gv) => ({ kind: 'group', type: 'checkbox', group: 0, var: 0, gv })),
			...['b', UNDEF].map((gv) => ({ kind: 'group', type: 'checkbox', group: 1, var: 1, gv }))
		],
		pre: [{ el: 0, checked: false }, { el: 2, checked: false }]
	});

/* ---------- write or compare ---------- */

/** @param {string} dir @returns {string[]} */
const list = (dir) => fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((f) => f.isFile()).map((f) => path.relative(dir, path.join(f.parentPath, f.name))) : [];

if (check) {
	const problems = [];
	for (const [file, content] of files) {
		const p = path.join(OUT, file);
		if (!fs.existsSync(p)) problems.push(`missing: ${file}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${file}`);
	}
	for (const file of list(OUT)) if (!files.has(file)) problems.push(`extra: ${file}`);
	if (problems.length) {
		console.error(`${path.relative(ROOT, OUT)}:\n  ${problems.join('\n  ')}\nRun: node tools/lean-packages/${KEY}.js`);
		process.exit(1);
	}
	console.log(`${path.relative(ROOT, OUT)} is up to date (${files.size} files)`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [file, content] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, file)), { recursive: true });
		fs.writeFileSync(path.join(OUT, file), content);
	}
	console.log(`wrote ${files.size} files to ${path.relative(ROOT, OUT)}`);
}
