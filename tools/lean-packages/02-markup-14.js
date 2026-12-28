#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-14) for the values of textarea, select and option elements that
 * attributes, spread attributes and content give, from the Lean models of the package 02-markup-14: `svelte-model form-controls`
 * (formal/lean/SvelteRender/Pkg02Markup14*.lean) for a page on the client, and `svelte-model form-ssr`
 * (formal/lean/SvelteSSR/Pkg02Markup14*.lean) for the server output.
 *
 * A runtime test is a page with variables, controls, and steps: assignments, choices and edits of the user, resets of the form,
 * `flush` and `tick`. It compares the controls after the mount, each flush and each tick with the states of the model. The tests whose
 * names start with `defect-` have the inputs for which svelte 5.59.2 is known to differ from the specification (Annex F); they are
 * listed in tests/adapters/reference.expected-failures.json.
 *
 * Usage: node tools/lean-packages/02-markup-14.js [--check]
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from './lib/exec-model.js';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '02-markup-14';
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

/** @type {Map<string, string>} */
const files = new Map();

/** @param {string} command @param {any} input */
const model = (command, input) => JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', timeout: 20000 }));

/* ---------- values, in the JSON form of `form-controls` ---------- */

const UNDEF = { undefined: true };
let ids = 0;
/** @param {any[]} items */
const arr = (...items) => ({ arr: ++ids, items });
const obj = () => ({ obj: ++ids });

/** The JavaScript source of a value. @param {any} v @returns {string} */
function js(v) {
	if (v === null || typeof v !== 'object') return JSON.stringify(v);
	if (v.undefined) return 'undefined';
	if (v.items) return `[${v.items.map(js).join(', ')}]`;
	return `objects.o${v.obj}`;
}

/* ---------- templates ---------- */

/** @param {any} e @returns {string} */
const expr = (e) => ('var' in e ? `v${e.var}` : 'item' in e ? 'o' : js(e.lit));
/** @param {string} s */
const escape = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;');
/** @param {any} c a chunk */
const chunk = (c) => (typeof c === 'string' ? escape(c) : `{${expr(c)}}`);

/** @param {any} i an item of a start tag */
function item(i) {
	if ('attr' in i) return ` ${i.attr}={${expr(i.e)}}`;
	if ('text' in i) return ` ${i.text}="${escape(i.s)}"`;
	if ('flag' in i) return ` ${i.flag}`;
	const o = `{ ${i.spread.map((/** @type {any[]} */ [k, e]) => `${k}: ${expr(e)}`).join(', ')} }`;
	return 'if' in i ? ` {...(v${i.if} ? ${o} : {})}` : ` {...${o}}`;
}

/** @param {any} o an option @returns {string} */
function option(o) {
	if ('each' in o) return `{#each v${o.each} as o (o)}${option(o.option)}{/each}`;
	if ('if' in o) return `{#if v${o.if}}${o.then.map(option).join('')}{/if}`;
	const value = o.value === undefined ? '' : typeof o.value.lit === 'string' ? ` value="${escape(o.value.lit)}"` : ` value={${expr(o.value)}}`;
	const html = `<option${value}${o.disabled ? ' disabled' : ''}${o.selected ? ' selected' : ''}${o.spread ? " {...{ title: 'x' }}" : ''}>${(o.kids ?? []).map(chunk).join('')}</option>`;
	return o.group ? `<optgroup disabled label="g">${html}</optgroup>` : html;
}

/** @param {any} n a node of rich content @returns {string} */
function node(n) {
	if (typeof n === 'string') return escape(n);
	if ('e' in n) return `{${expr(n.e)}}`;
	if ('block' in n) return `{#if true}${n.block.map(node).join('')}{/if}`;
	if ('other' in n) return `<Wrap>${n.other.map(node).join('')}</Wrap>`;
	return `<${n.tag}${(n.attrs ?? []).map((/** @type {string[]} */ [k, v]) => ` ${k}="${v}"`).join('')}>${n.kids.map(node).join('')}</${n.tag}>`;
}

/** @param {any} e a control */
function element(e) {
	if (e.nodes) return `<div class="e">${e.nodes.map(node).join('')}</div>`;
	const dflt = e.default === undefined ? '' : typeof e.default.lit === 'string' ? ` defaultValue="${escape(e.default.lit)}"` : ` defaultValue={${expr(e.default)}}`;
	if (e.items) {
		const own = e.own ? `<selectedcontent>${e.own.map(chunk).join('')}</selectedcontent>\n\t` : '';
		return `<select class="e"${e.size ? ' size="3"' : ''}${e.items.map(item).join('')}>\n\t${own}${e.options.map(option).join('\n\t')}\n</select>`;
	}
	if (e.value) return `<textarea class="e" value=${e.value.length === 1 && typeof e.value[0] !== 'string' ? chunk(e.value[0]) : `"${e.value.map(chunk).join('')}"`}${dflt}></textarea>`;
	return `<textarea class="e"${dflt}>${(e.content ?? []).map(chunk).join('')}</textarea>`;
}

/** @param {any} s a step @param {any[]} els */
function stepSource(s, els) {
	if (s === 'flush') return 'flushSync();';
	if (s === 'tick') return 'await tick();';
	if ('assign' in s) return `instance.set(${s.assign}, ${js(s.to)});`;
	if ('reset' in s) return `target.querySelector('form').reset();`;
	const e = `els[${s.el}]`;
	if ('edit' in s) return `${e}.value = ${JSON.stringify(s.edit)};`;
	return els[s.el].many ? `[...${e}.options].forEach((o, i) => (o.selected = ${JSON.stringify(s.pick)}.includes(i)));` : `${e}.selectedIndex = ${s.pick[0] ?? -1};`;
}
/** @param {any} s */
const label = (s) =>
	typeof s === 'string' ? s : 'assign' in s ? `v${s.assign} = ${js(s.to)}` : 'reset' in s ? 'reset' : 'pick' in s ? `choice of ${JSON.stringify(s.pick)} in ${s.el}` : `edit of ${s.el}`;

/**
 * @typedef {{ vars: any[], els: any[], steps?: any[], modes?: string[], attrs?: boolean, dev?: boolean, proxy?: boolean }} Case
 * `attrs`: also compares the attributes of the selects. `proxy`: the variables are state proxies.
 * @param {string} name @param {string[]} spec @param {string} description @param {Case} c
 */
function test(name, spec, description, c) {
	const modes = c.modes ?? ['client', 'hydrate'];
	const steps = c.steps ?? [];
	// the server output marks the selected options and shows a default value as content: these are compared on a client mount only
	const client = !modes.includes('hydrate');
	const els = c.els.map(({ many, ...e }) => e);
	/** @type {any[][]} */
	const states = model('form-controls', { vars: c.vars, els, steps }).states;
	if (!states) throw new Error(`${name}: the model has an error`);
	const kinds = new Set(els.map((e) => (e.nodes ? 'nodes' : e.items ? 'select' : 'area')));
	const settled = (/** @type {number} */ k) => k === 0 || typeof steps[k - 1] === 'string' || 'reset' in steps[k - 1];
	const expected = states.map((s, k) => !settled(k) ? null : s.map((m, i) => {
		if (els[i].nodes) {
			if (m.created !== m.hydrated) throw new Error(`${name}: the hydration differs`);
			return m.created;
		}
		if (!els[i].items) return client ? [m.value, m.defaultValue] : m.value;
		return {
			options: m.options.map((/** @type {any[]} */ o, /** @type {number} */ j) => [o[0], o[1], ...(client ? [o[2]] : []), m.texts[j]]),
			...(c.attrs ? { attrs: m.attrs.map((/** @type {string[]} */ a) => a.join('=')).sort() } : {}),
			...('selectedcontent' in m ? { selectedcontent: m.selectedcontent } : {})
		};
	}));
	const warnings = states.at(-1)?.reduce((n, m) => n + (m.warnings ?? 0), 0);

	const objects = [...new Set([...JSON.stringify([c.vars, els, steps]).matchAll(/"obj":(\d+)/g)].map((m) => m[1]))];
	const body = els.map(element).join('\n');
	const reset = steps.some((s) => typeof s === 'object' && 'reset' in s);
	const wrap = body.includes('<Wrap>');
	if (wrap) files.set(`${name}/Wrap.svelte`, `<script>\n\tlet { children } = $props();\n</script>\n\n{@render children()}\n`);
	files.set(`${name}/main.svelte`, `<script>
${wrap ? "\timport Wrap from './Wrap.svelte';\n" : ''}${objects.length ? `\t// the objects that the test also uses\n\texport const objects = { ${objects.map((n) => `o${n}: { id: ${n} }`).join(', ')} };\n` : ''}${c.vars.map((v, i) => `\tlet v${i} = $state${c.proxy ? '' : '.raw'}(${js(v)});`).join('\n')}

	export function set(i, v) {
${c.vars.map((_, i) => `\t\tif (i === ${i}) v${i} = v;`).join('\n')}
	}
</script>

${reset ? `<form>\n${body}\n</form>` : body}
`);

	const read = [
		...(kinds.has('nodes') ? [`e.nodeName === 'DIV' ? e.innerHTML.replace(/<!--[^]*?-->/g, '')`] : []),
		...(kinds.has('select') ? [`e.nodeName === 'SELECT' ? {
				options: [...e.options].map((o) => [o.value, o.selected, ${client ? "o.hasAttribute('selected'), " : ''}o.textContent])${c.attrs ? `,
				attrs: [...e.attributes].filter((a) => a.name !== 'class').map((a) => \`\${a.name}=\${a.value}\`).sort()` : ''}${els.some((e) => e.own) ? `,
				...(e.querySelector('selectedcontent') && { selectedcontent: e.querySelector('selectedcontent').textContent })` : ''}
			}`] : []),
		client ? '[e.value, e.defaultValue]' : 'e.value'
	].join('\n\t\t\t: ');
	files.set(`${name}/test.js`, `// Generated by tools/lean-packages/${KEY}.js from the Lean model of form controls
// (formal/lean/SvelteRender/Pkg02Markup14*.lean, Annex D, \`form-controls\`). Do not edit: regenerate.
import { defineTest } from '#harness';

// ${[
	...(kinds.has('select') ? [`of each select its options (value, selectedness, ${client ? 'selected attribute, ' : ''}text)`] : []),
	...(kinds.has('area') ? [`of each textarea its value${client ? ' and default value' : ''}`] : []),
	...(kinds.has('nodes') ? ['the content'] : [])
].join(', ')}; after the mount and after each flush, tick and reset
const expected = [
${expected.map((s) => `\t${JSON.stringify(s)}`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${JSON.stringify(modes)},${c.dev === undefined ? '' : `\n\tcompileOptions: { dev: ${c.dev} },`}${warnings ? `\n\truntimeWarnings: Array(${warnings}).fill('select_multiple_invalid_value'),` : ''}

	async test({ target, assert${steps.includes('flush') ? ', flushSync' : ''}${steps.includes('tick') ? ', tick' : ''}${steps.length ? ', instance' : ''} }) {
		const els = target.querySelectorAll('.e');${objects.length && steps.length ? '\n\t\tconst { objects } = instance;' : ''}
		const compare = (k, label) => {
			const got = [...els].map((e) => ${read});
			assert.deepEqual(got, expected[k], \`\${label}: \${JSON.stringify(got)} instead of \${JSON.stringify(expected[k])}\`);
		};
		compare(0, 'mount');
${steps.map((s, k) => `\t\t${stepSource(s, c.els)}${settled(k + 1) ? `\n\t\tcompare(${k + 1}, ${JSON.stringify(`${k + 1}: ${label(s)}`)});` : ''}\n`).join('')}	}
});
`);
}

/* ---------- cases on the client ---------- */

const assign = (/** @type {number} */ b, /** @type {any} */ to) => ({ assign: b, to });
const pick = (/** @type {number} */ el, /** @type {number[]} */ ...ks) => ({ el, pick: ks });
const lit = (/** @type {any} */ x) => ({ lit: x });
const v = (/** @type {number} */ n) => ({ var: n });
/** An option with a value attribute, and without. @param {any} x @param {any} [more] */
const opt = (x, more) => ({ value: lit(x), kids: ['t'], ...more });
const text = (/** @type {any[]} */ kids, /** @type {any} */ more) => ({ kids, ...more });
const each = (/** @type {number} */ b, /** @type {any} */ option) => ({ each: b, option });
const itemOpt = { value: { item: true }, kids: ['t'] };
/** @param {any[]} items @param {any[]} options @param {any} [more] */
const select = (items, options, more) => ({ items, options, ...more });
const value = (/** @type {any} */ e) => ({ attr: 'value', e });
const multiple = { flag: 'multiple' };
const many = { many: true };

{
	const o = obj();
	const options = [{ value: lit('1'), kids: ['one'] }, opt(1), opt(true), opt(null), opt(UNDEF), opt(o), text([lit(2)]), text([lit(o)]), text(['x']), opt(1), { value: v(1), kids: ['w'] }, text([v(2)])];
	test('option-value', ['html.option.value', 'html.option.implicit-value', 'html.select.value'],
		'an option has the String of its value attribute as its value, the empty String for undefined and null, and is matched by the value itself; without the attribute, by the value of a single expression tag, or by its text',
		{
			vars: [1, 'w', 3, arr(1, o, null, 'x')],
			els: [select([value(v(0))], options), select([multiple, value(v(3))], options, many)],
			steps: [...['1', true, null, UNDEF, o, 2, '2', 'x', 'w', 3, 'true'].flatMap((x) => [assign(0, x), 'flush']), assign(3, arr('1', 2, 3, 'w', UNDEF)), 'tick', assign(1, null), assign(0, 'none'), 'tick', assign(2, 'none'), assign(1, 5), assign(3, arr(5, 'none')), 'tick']
		});
	test('select-value-proxy', ['html.select.value'],
		'the values of the options and of a select are compared as the underlying objects of state proxies',
		{ proxy: true, vars: [o, o], els: [select([value(v(0))], [opt('a'), { value: v(1), kids: ['t'] }])] });
}

test('select-value', ['html.select.value', 'html.select.value-update'],
	'a select selects the first option that matches its value, over selected attributes and disabled options, and none if no option matches, also for null and for a value that becomes undefined; the value is no DOM attribute',
	{
		attrs: true,
		vars: ['b', null, 'zz', 't'],
		els: [
			select([value(v(0)), { attr: 'title', e: v(3) }], [opt('a', { selected: true }), opt('b'), opt('b'), opt('c', { disabled: true })]),
			select([value(v(1))], [opt('a', { selected: true }), opt('')]),
			select([value(v(2))], [opt('a'), opt('b', { selected: true })]),
			select([{ text: 'value', s: 'b' }], [opt('a'), opt('b'), opt(1)]),
			select([{ text: 'value', s: 'none' }], [opt('a')])
		],
		steps: [assign(0, 'c'), assign(1, ''), 'flush', pick(0, 0), assign(3, 'u'), 'flush', assign(0, null), assign(2, 'b'), 'flush', assign(0, 'a'), 'flush', assign(0, UNDEF), assign(2, UNDEF), 'flush']
	});

test('value-update', ['html.select.value-update', 'html.select.value'],
	'when options are added, removed, moved or given another value, the selection matches the current value again before the next task, whatever the host and the user have selected meanwhile',
	{
		vars: ['c', arr('a', 'b'), 0, 'w', arr('b', 'c')],
		els: [
			select([value(v(0))], [each(1, itemOpt), { if: 2, then: [opt('c', { selected: true }), opt('n')] }]),
			select([value(v(0))], [each(1, text([{ item: true }])), { value: v(3), kids: ['t'] }]),
			select([value(v(0))], [each(1, itemOpt)], { size: true }),
			select([multiple, value(v(4))], [each(1, itemOpt), { value: v(3), kids: ['t'], selected: true }], many)
		],
		steps: [
			assign(1, arr('b', 'c', 'a')), 'tick', assign(1, arr('a', 'b')), 'tick', assign(2, 1), 'tick', assign(3, 'c'), 'tick', assign(1, arr('c', 'x')), 'tick', assign(3, 'd'), 'tick',
			assign(1, arr('x', 'b')), assign(0, 'b'), 'tick', pick(0, 0), pick(3, 0, 2), assign(1, arr('y', 'x')), 'tick', assign(1, arr()), 'tick', assign(4, arr()), assign(2, 0), 'tick', assign(1, arr('b', 'x')), 'tick'
		]
	});

test('value-update-undefined', ['html.select.value-update', 'html.select.value'],
	'while the value is one that has become undefined, a change of the options selects the first option whose value is undefined, and none if there is none, whatever the host and the user have selected meanwhile',
	{
		vars: ['b', arr('a', 'b'), 0],
		els: [
			select([value(v(0))], [each(1, itemOpt), { if: 2, then: [opt('s', { selected: true })] }]),
			select([value(v(0))], [each(1, itemOpt), { if: 2, then: [opt(UNDEF), opt(UNDEF)] }])
		],
		steps: [assign(0, UNDEF), 'tick', assign(1, arr('b', 'c')), 'tick', pick(0, 0), pick(1, 1), assign(2, 1), 'tick', pick(1, 0), assign(1, arr('c', 'd')), 'tick', assign(2, 0), 'tick']
	});

test('multiple-value', ['html.select.multiple-value', 'html.select.spread'],
	'a select with multiple selects exactly the options whose value the array includes, by an attribute or a spread attribute; an empty array deselects all',
	{
		vars: [arr('c', 1), 'x'],
		els: [
			select([multiple, value(v(0))], [opt('a', { selected: true }), opt(1), opt('1'), opt('c'), opt(1), text(['c'])], many),
			select([{ spread: [['multiple', lit(true)], ['value', v(0)], ['title', v(1)]] }], [opt('a'), opt(1), opt('c')], many)
		],
		steps: [assign(0, arr('a')), 'flush', pick(0, 1, 2), pick(1, 2), assign(1, 'y'), 'tick', assign(0, arr()), 'tick', assign(0, arr('1', 'none')), 'tick']
	});

test('spread', ['html.select.spread', 'html.select.value'],
	'the value property of a spread attribute selects as a value attribute after the options have been created and after each update of the attributes; the last of several values counts, and one that is not there any more is null',
	{
		attrs: true,
		vars: ['b', 't', 1, arr('a', 'b')],
		els: [
			select([{ spread: [['value', v(0)], ['title', v(1)]] }], [opt('a', { selected: true }), opt('b'), opt('c')]),
			select([value(lit('a')), { spread: [['value', v(0)]] }], [each(3, itemOpt)]),
			select([{ spread: [['value', v(0)]] }, value(lit('a'))], [opt('a'), opt('b')]),
			select([{ spread: [['value', v(0)], ['id', lit('i')]], if: 2 }], [opt('a'), opt('b')])
		],
		steps: [pick(0, 2), 'flush', assign(1, 'u'), 'flush', assign(0, 'c'), assign(3, arr('b', 'c')), 'tick', assign(0, 'a'), 'flush', assign(2, 0), 'flush', assign(2, 1), 'flush']
	});

test('no-value', ['html.select.spread'],
	'a select with a spread attribute without a value, or with one that is undefined, keeps the selection that the options, the host and the user give, also when options are added or removed',
	{
		vars: [arr('a', 'b'), 't', 0],
		els: [
			select([{ spread: [['title', v(1)]] }], [each(0, itemOpt), { if: 2, then: [opt('s', { selected: true })] }]),
			select([{ spread: [['id', lit('i')], ['value', lit(UNDEF)]] }], [opt('d', { disabled: true }), each(0, itemOpt)]),
			select([{ spread: [['title', v(1)]] }], [opt('p'), opt('q', { selected: true }), opt('r', { selected: true })]),
			select([multiple, { spread: [['title', v(1)]] }], [each(0, itemOpt), opt('s', { selected: true })], many)
		],
		steps: [pick(0, 1), pick(1, 2), pick(3, 0, 2), assign(1, 'u'), 'flush', assign(0, arr('b', 'c')), 'tick', assign(2, 1), 'tick', assign(0, arr('c')), 'tick', assign(2, 0), 'tick']
	});

test('multiple-dynamic', ['html.select.multiple-dynamic'],
	'a select whose multiple attribute is an expression or a property of a spread attribute has the initial selection of a select with this attribute; a later change keeps the selection and does not select the options with the selected attribute again',
	{
		attrs: true,
		vars: [false, arr('b', 'c')],
		els: [
			select([{ attr: 'multiple', e: v(0) }], [opt('a'), opt('b', { selected: true }), opt('c')]),
			select([{ spread: [['multiple', v(0)], ['id', lit('i')]] }], [opt('a', { selected: true }), opt('b', { selected: true })]),
			select([{ attr: 'multiple', e: v(0) }], [opt('a'), opt('b')]),
			select([{ attr: 'multiple', e: v(0) }, value(v(1))], [opt('a', { selected: true }), opt('b'), opt('c')])
		],
		steps: [pick(0, 2), pick(1, 0), 'tick', assign(0, true), 'tick', assign(0, ''), 'tick', assign(0, 1), 'tick']
	});
test('defect-multiple-dynamic', ['html.select.multiple-dynamic', 'html.select.spread'],
	'a select whose multiple attribute is an expression or a property of a spread attribute with a truthy value has every option with the selected attribute selected initially, and none if there is none; when the attribute goes away the last selected option stays',
	{
		vars: [true, 1],
		els: [
			select([{ attr: 'multiple', e: v(0) }], [opt('a', { selected: true }), opt('b'), opt('c', { selected: true })], many),
			select([{ spread: [['multiple', v(0)]] }], [opt('a'), opt('b')], many),
			select([{ spread: [['multiple', lit('')]], if: 1 }], [opt('a', { selected: true }), opt('b', { selected: true })], many)
		],
		steps: [pick(1, 0, 1), 'tick', assign(0, false), assign(1, 0), 'tick']
	});

for (const dev of [true, false]) {
	test(`multiple-warning-${dev ? 'dev' : 'prod'}`, ['html.select.multiple-invalid', 'html.select.multiple-nullish'],
		`a value of a select with multiple that is neither undefined, null nor an array emits the warning, undefined and null do not; no option gets selected (${dev ? 'development' : 'production'} mode)`,
		{
			dev, vars: [null, 5],
			els: [select([multiple, value(v(0))], [opt('a'), opt('b')], many), select([multiple, { spread: [['value', v(1)]] }], [opt('a'), opt('b')], many)],
			steps: [assign(0, 'x'), assign(1, UNDEF), 'flush', assign(0, UNDEF), assign(1, true), 'flush']
		});
}

const abc = () => [opt('a', { selected: true }), opt('b'), opt('c', { selected: true })];
test('multiple-undefined', ['html.select.multiple-nullish'],
	'a select with multiple whose value is undefined keeps the selection of its options, without a warning',
	{ vars: [UNDEF, 't', arr('a', 'b')], els: [select([multiple, value(v(0))], abc(), many), select([multiple, { spread: [['value', v(0)]] }], [each(2, itemOpt), opt('s', { selected: true })], many)], steps: [pick(0, 1), pick(1, 0), 'flush', assign(2, arr('b', 'c')), 'tick'] });
test('defect-multiple-nullish', ['html.select.multiple-nullish'],
	'a value that is or becomes undefined or null keeps the selection of a select with multiple, without a warning',
	{
		vars: [null, arr('a'), arr('c')],
		els: [select([multiple, value(v(0))], abc(), many), select([multiple, value(v(1))], abc(), many), select([multiple, { spread: [['value', v(2)]] }], abc(), many)],
		steps: [assign(1, null), assign(2, UNDEF), 'flush', pick(1, 1), assign(1, UNDEF), 'flush']
	});
for (const dev of [true, false]) {
	test(`defect-multiple-invalid-${dev ? 'dev' : 'prod'}`, ['html.select.multiple-invalid'],
		`a value of a select with multiple that is neither undefined, null nor an array keeps the selection and emits the warning (${dev ? 'development' : 'production'} mode)`,
		{
			dev, vars: ['b', arr('a')],
			els: [select([multiple, value(v(0))], abc(), many), select([multiple, value(v(1))], abc(), many)],
			steps: [assign(1, 5), 'flush', pick(1, 0, 1), assign(1, false), 'flush', assign(1, arr('c')), 'flush']
		});
}

{
	const dflt = (/** @type {any} */ e) => ({ attr: 'defaultValue', e });
	test('default-value', ['html.select.default-value'],
		'defaultValue marks and selects the options that match it when the select is created; a change moves the selected attributes and keeps the selection, also one that the user has not made; it is no DOM attribute',
		{
			modes: ['client'], attrs: true,
			vars: ['b', arr('a', 'c'), 'a', 'c', UNDEF],
			els: [
				select([dflt(v(0))], [opt('a'), opt('b'), opt('c'), opt('b')]),
				select([multiple, dflt(v(1))], [opt('a'), opt('b'), opt('c')], many),
				select([dflt(v(0)), value(v(2))], [opt('a'), opt('b'), opt('c')]),
				select([{ spread: [['defaultValue', v(3)], ['title', v(3)]] }], [opt('a'), opt('b'), opt('c')]),
				select([value(v(4)), { text: 'defaultValue', s: 'b' }], [opt('a'), opt('b')]),
				select([dflt(lit('none'))], [opt('a', { disabled: true }), opt('b')])
			],
			steps: ['tick', assign(0, 'c'), assign(1, arr('b')), assign(3, 'a'), 'flush', pick(0, 0), pick(1, 0, 2), pick(3, 1), assign(0, 'a'), assign(1, null), assign(3, 'c'), 'flush', { reset: true }, assign(0, 'b'), assign(1, arr('c', 'b')), 'tick', { reset: true }]
		});
	test('default-value-options', ['html.select.default-value'],
		'options that are created later and match the default value get the selected attribute and are selected, also after a choice of the user; without such an option the choice stays',
		{
			modes: ['client'],
			vars: [arr('a'), 'c', arr('b', 'c'), 'x'],
			els: [
				select([dflt(v(1))], [opt('z'), each(0, itemOpt), { value: v(3), kids: ['t'] }]),
				select([multiple, dflt(v(2))], [opt('z'), each(0, itemOpt)], many)
			],
			steps: ['tick', assign(0, arr('a', 'b')), 'tick', pick(0, 2), pick(1, 0, 2), assign(0, arr('b', 'a', 'd')), 'tick', assign(0, arr('b', 'c', 'a', 'd')), 'tick', pick(0, 3), assign(0, arr('b', 'a')), 'tick', assign(0, arr('b')), 'tick']
		});
	test('default-value-selected', ['html.select.default-value'],
		'the initial selection follows the default value also when options have selected attributes of their own: the options that do not match lose the attribute',
		{
			modes: ['client'],
			vars: ['a', arr('b', 'c'), 'b'],
			els: [
				select([dflt(v(0))], [opt('x'), opt('a'), opt('b', { selected: true }), opt('c', { selected: true })]),
				select([dflt(v(0))], [opt('b', { selected: true }), opt('x'), opt('a')]),
				select([dflt(v(0))], [opt('x'), opt('a', { selected: true }), opt('a', { selected: true })]),
				select([multiple, dflt(v(1))], [opt('a', { selected: true }), opt('b'), opt('c', { selected: true }), opt('d', { selected: true })], many),
				select([dflt(v(0))], [opt('a', { selected: true }), opt('a'), opt('c', { selected: true })])
			],
			steps: ['tick', { reset: true }, assign(0, 'c'), assign(1, arr('d')), 'flush', { reset: true }]
		});
	test('default-value-inserted', ['html.select.default-value'],
		'an inserted option that matches the default value is selected also when the user has selected an option after it',
		{
			modes: ['client'],
			vars: [arr('a', 'y', 'z'), 'b'],
			els: [select([dflt(v(1))], [each(0, itemOpt)]), select([dflt(v(1))], [each(0, itemOpt)], { size: true })],
			steps: ['tick', pick(0, 2), pick(1, 1), assign(0, arr('b', 'a', 'y', 'z')), 'tick', pick(0, 3), assign(0, arr('b', 'y', 'z')), 'tick']
		});
}

{
	const area = (/** @type {any} */ e) => e;
	test('textarea', ['html.textarea.static-content', 'html.textarea.dynamic-content', 'html.textarea.value-attribute'],
		'text content is the value of a textarea; content with an expression tag is a value with the same chunks, updated when it changes, without a leading line feed; a value attribute sets the value property, to the empty String for undefined and null',
		{
			vars: ['x', 1, null],
			els: [
				area({ content: [' <b>&amp;\n t '] }), area({ content: ['\nst'] }), area({ content: [v(0)] }), area({ content: ['\na', v(1), ' b\n', v(2), v(0)] }),
				area({ content: [v(0), '\n'] }), area({ value: [v(0)] }), area({ value: ['\na', v(1), v(2)] }), area({ value: ['plain'] }), area({ value: [v(1)] }), area({ content: [] })
			],
			steps: [assign(0, '\ny'), assign(1, 0), assign(2, 'z'), 'flush', { el: 0, edit: 'typed' }, { el: 5, edit: 'typed' }, { el: 6, edit: 'typed' }, assign(1, true), 'flush', assign(0, null), assign(1, UNDEF), 'flush']
		});
	test('textarea-default', ['html.textarea.static-content', 'html.textarea.dynamic-content', 'html.textarea.value-attribute'],
		'static text and a defaultValue attribute give the default value, which a form reset shows again; a value and dynamic content do not, and the attributes are no DOM attributes',
		{
			modes: ['client'], vars: ['x', 'd', null],
			els: [area({ content: ['\n\nst'] }), area({ content: ['a', v(0)] }), area({ value: [v(0)] }), area({ content: [], default: v(1) }), area({ value: [v(0)], default: v(1) }), area({ value: [v(2)], default: v(1) })],
			steps: [{ el: 0, edit: 'typed' }, { el: 3, edit: 'typed' }, assign(1, 'dd'), 'flush', { reset: true }, assign(0, 'y'), 'flush', assign(2, 'w'), 'flush', assign(2, null), assign(1, 'z'), 'flush', { reset: true }]
		});
}

{
	const tag = (/** @type {string} */ tag, /** @type {any[]} */ ...kids) => ({ tag, kids });
	test('rich', ['html.customizable-select.rich'],
		'elements inside option, optgroup and select elements are DOM elements after a client mount and after hydration, also inside blocks and components, on a host whose parser drops them (jsdom)',
		{
			vars: ['x'],
			els: [
				{ nodes: [tag('select', tag('option', tag('b', 'bold'), ' text'), tag('option', 'plain'), tag('option', 'a ', { block: [tag('i', { e: v(0) })] }))] },
				{ nodes: [tag('select', tag('button', tag('span', 'open')), tag('optgroup', tag('div', tag('option', tag('em', 'e'))), tag('option', 'o')), { block: [tag('option', 'q')] })] },
				{ nodes: [tag('select', { block: [tag('optgroup', { block: [tag('legend', 'l')] }, tag('option', { e: v(0) }))] }, tag('option', { other: [tag('u', 'w')] }))] },
				{ nodes: [tag('select', { other: [tag('option', tag('s', 'k'))] }, tag('div', tag('p', 'd')))] }
			]
		});
	test('selectedcontent', ['html.customizable-select.selectedcontent'],
		'on a host without customizable select elements a selectedcontent element is an ordinary element whose content does not follow the selection',
		{
			vars: ['own', 'b'],
			els: [select([value(v(1))], [opt('a', { kids: ['A'] }), opt('b', { kids: ['B', v(0)] })], { own: ['c ', v(0)] })],
			steps: [assign(1, 'a'), 'tick', pick(0, 1), 'tick', assign(0, 'new'), 'tick']
		});
}

/* ---------- what svelte 5.59.2 does otherwise on the client ---------- */

test('defect-option-implicit-spread', ['html.option.implicit-value'],
	'an option with a spread attribute that has no value property, and with a single expression tag, has the value of the expression',
	{ vars: [2], els: [select([value(v(0))], [text([lit(1)], { spread: true }), text([lit(2)], { spread: true })]), select([multiple, value(lit(arr(1)))], [text([lit(1)], { spread: true }), text(['b'], { spread: true })], many)] });
test('defect-value-update-text', ['html.select.value-update'],
	'when the text or the expression of an option without a value attribute changes, it has another value, and the selection matches the value of the select again',
	{
		vars: [2, 1, 'x'],
		els: [select([value(v(0))], [text(['a']), text([v(1)])]), select([value(lit('yb'))], [text(['a']), text([v(2), 'b'])])],
		steps: [assign(1, 2), assign(2, 'y'), 'tick', assign(1, 3), 'tick']
	});
test('defect-spread-value-undefined', ['html.select.value-update', 'html.select.spread'],
	'while the value property of a spread attribute is one that has become undefined, a change of the options selects the first option whose value is undefined, and none for an option whose value is null',
	{
		vars: ['b', arr('a', 'b'), 0],
		els: [
			select([{ spread: [['value', v(0)]] }], [each(1, itemOpt), { if: 2, then: [opt(UNDEF)] }]),
			select([{ spread: [['value', v(0)]] }], [each(1, itemOpt), { if: 2, then: [opt(null)] }])
		],
		steps: [assign(0, UNDEF), 'tick', assign(2, 1), 'tick']
	});

/* ---------- the server ---------- */

const NAN = { num: 'NaN' };
const NEG = { num: '-0' };
const SUNDEF = { undef: true };

/** A value of `form-ssr` as JavaScript. @param {any} v @returns {string} */
function sjs(v) {
	if (typeof v === 'string') return `'${v.replace(/[\\']/g, '\\$&').replace(/\n/g, '\\n').replace(/<\//g, '<\\/')}'`;
	if (v === null || typeof v !== 'object') return String(v);
	if (v.num) return v.num;
	if (v.arr) return `[${v.arr.map(sjs).join(', ')}]`;
	if (v.obj) return `{ ${v.obj.map((/** @type {[string, any]} */ [k, x]) => `${k}: ${sjs(x)}`).join(', ')} }`;
	return 'undefined';
}
/** @param {any} p */
const part = (p) => ('text' in p ? escape(p.text) : `{${p.e}}`);
/** @param {any[]} i */
const sitem = (i) => i[0] === 'spread' ? ` {...${i[1]}}` : i.length === 2 ? ` ${i[1]}` : 'text' in i[2] ? ` ${i[1]}="${part(i[2])}"` : ` ${i[1]}={${i[2].e}}`;
/** @param {any[]} n @returns {string} */
function snode(n) {
	const all = (/** @type {any[][]} */ ns) => ns.map(snode).join('');
	switch (n[0]) {
		case 'text': return n.slice(1).map(part).join('');
		case 'area': return `<textarea${n[1].map(sitem).join('')}>${n[2].map(part).join('')}</textarea>`;
		case 'option': return `<option${n[1].map(sitem).join('')}>${n[2]}</option>`;
		case 'el': return `<${n[1]}${n[2].map(sitem).join('')}>${all(n[3])}</${n[1]}>`;
		case 'if': return `{#if ${n[1]}}${all(n[2])}{:else}${all(n[3])}{/if}`;
		case 'each': return `{#each ${n[1]} as ${n[2]}}${all(n[3])}{:else}${all(n[4])}{/each}`;
	}
	throw new Error('unknown node ' + JSON.stringify(n));
}
const REFS = [['amp;', '&'], ['lt;', '<'], ['nbsp;', '\u00a0'], ['quot;', '"']];

/** @param {string} name @param {string[]} spec @param {string} description @param {{ vars?: Record<string, any>, body: any[][] }} page */
function server(name, spec, description, page) {
	const out = model('form-ssr', { refs: REFS, ...page });
	if (typeof out.body !== 'string') throw new Error(`${name}: ${JSON.stringify(out)}`);
	files.set(`${name}/main.svelte`, `<script>\n${Object.entries(page.vars ?? {}).map(([k, v]) => `\tlet ${k} = $state(${sjs(v)});\n`).join('')}</script>\n\n${page.body.map(snode).join('\n')}\n`);
	const html = out.body.replace(/<!--[^<>]*-->/g, '');
	const areas = html.match(/<textarea[^>]*>[^]*?<\/textarea>/g);
	files.set(`${name}/test.js`, `// Generated by tools/lean-packages/${KEY}.js from the Lean model of server rendering
// (formal/lean/SvelteSSR/Pkg02Markup14*.lean, Annex D, \`form-ssr\`). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	kind: 'ssr',
	html: ${sjs(html)}${areas ? `,

	// the comparison of \`html\` ignores white space at the start of an element
	testServer({ html, assert }) {
		assert.deepEqual(html.match(/<textarea[^>]*>[^]*?<\\/textarea>/g), [${areas.map(sjs).join(', ')}]);
	}` : ''}
});
`);
}

const t = (/** @type {string} */ text) => ({ text });
const e = (/** @type {string} */ expr) => ({ e: expr });
const attr = (/** @type {string} */ n, /** @type {any[]} */ ...v) => ['attr', n, ...v];
const spread = (/** @type {string} */ x) => ['spread', x];
const area = (/** @type {any[][]} */ items, /** @type {any[]} */ ...ps) => ['area', items, ps];
const sel = (/** @type {any[][]} */ items, /** @type {any[][]} */ ...cs) => ['el', 'select', items, cs];
/** An option with content given by its source, and with one expression tag. */
const so = (/** @type {any[][]} */ items, /** @type {string} */ src) => ['option', items, src];
const eo = (/** @type {any[][]} */ items, /** @type {any[]} */ ...ps) => ['el', 'option', items, [['text', ...ps]]];

server('server-textarea', ['html.textarea.server'],
	'the value of a textarea is its escaped text, from a value attribute, text content or content with expression tags; undefined and null give no text; a line feed is added before text that starts with one',
	{
		vars: { a: 'a<b>&amp;"</textarea>', n: null, u: SUNDEF, z: 0, f: false, l: { arr: [1, 'x'] } },
		body: [
			area([attr('value', e('a'))]), area([attr('value', e('z')), attr('id', t('b'))]), area([attr('value', e('n'))]), area([attr('value', e('u'))]), area([attr('value', e('f'))]), area([attr('value', e('l'))]),
			area([attr('value', t('\nx'))]), area([], t(' text\n')), area([], t('\n\nx')), area([], t('a '), e('a'), t('\n'), e('n'), e('z')), area([attr('id', t('c'))], e('z')),
			area([], t('\n\n'), e('z')), area([])
		]
	});
server('defect-server-textarea-spread', ['html.textarea.server', 'html.textarea.server-default-value'],
	'a value and a defaultValue property of a spread attribute give the text of a textarea',
	{ vars: { s: { obj: [['value', '<s>'], ['id', 'i']] }, d: { obj: [['defaultValue', 'sp']] } }, body: [area([spread('s')]), area([spread('d')])] });
server('defect-server-value-case', ['html.textarea.server'],
	'the name of the value attribute of a textarea is compared in lower case',
	{ vars: { z: 'x' }, body: [area([attr('Value', e('z'))])] });
server('defect-server-textarea-newline', ['html.textarea.server'],
	'a line feed is added before the value of a textarea that starts with one also when an expression gives it',
	{ vars: { v: '\nx' }, body: [area([attr('value', e('v'))]), area([], e('v'), t('.'))] });
server('defect-server-textarea-default', ['html.textarea.server-default-value'],
	'a defaultValue attribute of a textarea without a value and content is its escaped text',
	{ vars: { d: '<b>', n: null }, body: [area([attr('defaultValue', t('text'))]), area([attr('defaultValue', e('d')), attr('id', t('i'))]), area([attr('defaultValue', e('n'))]), area([attr('value', e('n')), attr('defaultValue', t('e'))])] });

const values = [1, '1', 0, NAN, true, null, SUNDEF, ''];
const all = values.map((_, i) => eo([attr('value', e(`v${i}`))], t(`o${i}`)));
const vars = Object.fromEntries(values.map((v, i) => [`v${i}`, v]));
server('server-select', ['html.select.server', 'html.select.server-compare'],
	'an option of a select gets the selected attribute when its value is strictly equal to the value of the select: NaN matches nothing, -0 matches 0, and an array without multiple matches nothing; the value attribute is omitted',
	{
		vars: { ...vars, neg: NEG, xs: { arr: [1] }, none: 'zz' },
		body: ['v0', 'v1', 'neg', 'v3', 'v4', 'v5', 'v7', 'xs', 'none'].map((x) => sel([attr('value', e(x))], ...all))
	});
server('server-select-multiple', ['html.select.server', 'html.select.server-compare'],
	'with multiple and an array, each option whose value the array includes is selected, NaN as well; a value that is no array is compared as without multiple; an option keeps a selected attribute of its own',
	{
		vars: { ...vars, xs: { arr: [NAN, '1', NEG, SUNDEF] }, no: false, sp: { obj: [['multiple', true], ['value', { arr: ['1'] }]] } },
		body: [
			sel([attr('multiple'), attr('value', e('xs'))], ...all), sel([attr('multiple', e('v4')), attr('value', e('xs'))], ...all), sel([attr('multiple', e('no')), attr('value', e('xs'))], ...all),
			sel([attr('multiple'), attr('value', e('v1'))], ...all), sel([spread('sp')], ...all), sel([attr('multiple'), attr('value', { e: 'xs' })], eo([attr('value', e('v0')), attr('selected')], t('s')), eo([attr('selected'), attr('value', e('v1'))], t('s')))
		]
	});
server('server-option-value', ['html.select.server-compare', 'html.option.implicit-value'],
	'the value of an option is that of its value attribute, else that of its single expression tag, else its text after the white space handling',
	{
		vars: { one: 1, s: '1', a: 'a > b', x: 'x  y', y: 'x y' },
		body: ['one', 's', 'a', 'x', 'y'].map((v) => sel([attr('value', e(v))], eo([], e('one')), so([], '1'), so([], ' 1\n\t'), so([], '\n a > b '), so([], ' x  y '), eo([attr('value', e('a'))], e('x'))))
	});
server('defect-server-option-text', ['html.select.server-compare'],
	'the text of an option is compared decoded and not escaped',
	{ vars: { a: 'a & <b>', ea: 'a &amp; &lt;b>' }, body: ['a', 'ea'].map((v) => sel([attr('value', e(v))], so([], 'a &amp; &lt;b> '), so([], 'x'))) });
server('defect-server-option-undefined', ['html.select.server'],
	'a select without a value selects no option whose value is undefined',
	{ vars: { u: SUNDEF, no: { obj: [['id', 'i']] } }, body: [sel([], eo([attr('value', e('u'))], t('t')), eo([], e('u'))), sel([spread('no')], eo([attr('value', e('u'))], t('t')))] });
server('server-select-content', ['html.select.server'],
	'options in optgroup elements and blocks are compared as well; a select without a value selects no option',
	{
		vars: { v: 'b', xs: { arr: ['a', 'b'] }, yes: true, sp: { obj: [['value', 'a']] }, no: { obj: [['id', 'i']] } },
		body: [
			sel([attr('value', e('v'))], ['el', 'optgroup', [attr('label', t('g'))], [eo([attr('value', t('b'))], t('t'))]], ['each', 'xs', 'x', [eo([attr('value', e('x'))], t('t'))], []], ['if', 'yes', [eo([], e('v'))], []]),
			sel([attr('value', e('v')), spread('sp')], ['each', 'xs', 'x', [eo([], e('x'))], []]),
			sel([], eo([], e('v')), eo([attr('selected'), attr('value', t('a'))], t('t'))), sel([spread('no')], eo([attr('value', e('v'))], t('t')))
		]
	});
server('server-select-default', ['html.select.default-value'],
	'the server omits a defaultValue of a select and marks the options that match it, when the select has no value or one that is undefined',
	{
		vars: { d: 'b', u: SUNDEF, a: 'a', n: null, xs: { arr: ['a', 'b'] } },
		body: [
			[attr('defaultValue', e('d'))], [attr('defaultValue', t('a'))], [attr('multiple'), attr('defaultValue', e('xs'))], [attr('defaultValue', e('d')), attr('value', e('u'))], [attr('value', e('a')), attr('defaultValue', e('d'))], [attr('value', e('n')), attr('defaultValue', e('d'))]
		].map((items) => sel(items, eo([attr('value', t('a'))], t('t')), eo([attr('value', e('d'))], t('t')), eo([attr('value', t('c'))], t('t'))))
	});

/* ---------- write or compare ---------- */

/** @param {string} dir @returns {string[]} */
const list = (dir) => fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(dir, path.join(e.parentPath, e.name))) : [];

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
