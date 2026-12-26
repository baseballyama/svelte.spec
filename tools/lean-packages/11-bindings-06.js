#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-11-bindings-06) for bound selects whose options change and for form
 * resets, from the Lean model (formal/lean/SvelteRender/Pkg11Bindings06*.lean, `svelte-model bindings-forms`, whose definitions
 * the theorems of the package are about).
 *
 * A case is a page: variables, inputs and selects bound to them, each in a form, and steps: assignments, edits and choices of the
 * user with their events, resets of a form with the listeners of the `reset` event, `flush` and `tick`. The test compares the
 * variables after the mount and after each step, and the controls after the mount and after each tick, with the states of the
 * model (the `selected` attribute of an option on a client mount only), and the number of `select_multiple_invalid_value` warnings of the whole run.
 *
 * Usage: node tools/lean-packages/11-bindings-06.js [--check]
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '11-bindings-06';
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
const obj = () => ({ obj: ++ids });
/** @param {number} length */
const list = (length) => ({ files: ++ids, length });

/** The JavaScript source of a value. @param {any} v @returns {string} */
function js(v) {
	if (v === null || typeof v !== 'object') return JSON.stringify(v);
	if (v.undefined) return 'undefined';
	if (v.items) return `[${v.items.map(js).join(', ')}]`;
	if (v.files) return `fileList(${v.length})`;
	return `objects.o${v.obj}`;
}

/* ---------- templates ---------- */

/** @param {any} e */
const expr = (e) => ('var' in e ? `v${e.var}` : 'item' in e ? 'o' : js(e.lit));

/** @param {any} o an option @returns {string} */
function option(o) {
	if ('each' in o) return `{#each v${o.each} as o (o)}${option(o.option)}{/each}`;
	if ('if' in o) return `{#if v${o.if}}${o.then.map(option).join('')}{/if}`;
	const value = o.value === undefined ? '' : typeof o.value.lit === 'string' ? ` value="${o.value.lit}"` : ` value={${expr(o.value)}}`;
	const kids = (o.kids ?? []).map((/** @type {any} */ k) => (typeof k === 'string' ? k : `{${expr(k)}}`)).join('');
	const html = `<option${value}${o.disabled ? ' disabled' : ''}${o.selected ? ' selected' : ''}>${kids}</option>`;
	return o.group ? `<optgroup disabled label="g">${html}</optgroup>` : html;
}

/** @param {any} e a control */
function element(e) {
	const bound = `{v${e.var}}`;
	if (e.select) {
		const dflt = e.default === undefined ? '' : typeof e.default.lit === 'string' ? ` defaultValue="${e.default.lit}"` : ` defaultValue={${expr(e.default)}}`;
		return `<select class="e"${e.multiple ? ' multiple' : ''}${e.size ? ' size="3"' : ''} bind:value=${bound}${dflt}>\n\t\t${e.options.map(option).join('\n\t\t')}\n\t</select>`;
	}
	if (e.type === 'textarea') return `<textarea class="e" bind:value=${bound}>${(e.kids ?? []).join('')}</textarea>`;
	const value = 'gv' in e ? (typeof e.gv === 'string' ? ` value="${e.gv}"` : ` value={${js(e.gv)}}`) : '';
	const dflt = 'defaultValue' in e ? ` defaultValue="${e.defaultValue}"` : '';
	return `<input class="e" type="${e.type}"${e.name ? ` name="${e.name}"` : ''}${value}${dflt}${e.defaultChecked ? ' defaultChecked={true}' : ''} bind:${e.kind}=${bound} />`;
}
/** @param {any} e the control for the model */
const forModel = (e) =>
	e.select ? e : {
		...e,
		defaults: 'defaultValue' in e || !!e.defaultChecked,
		attrs: [
			...(e.name ? [['name', e.name]] : []), ...('gv' in e ? [['value', String(e.gv)]] : []),
			...('defaultValue' in e ? [['value', e.defaultValue]] : []), ...(e.defaultChecked ? [['checked', '']] : [])
		]
	};

/* ---------- steps ---------- */

/** @param {any} s @param {any[]} els */
function stepSource(s, els) {
	if (s === 'flush') return 'flushSync();';
	if (s === 'tick') return 'await tick();';
	if ('assign' in s) return `instance.set(${s.assign}, ${js(s.to)});`;
	if ('reset' in s) {
		const listeners = (s.listeners ?? []).map((/** @type {any} */ l) =>
			`forms[${s.reset}].addEventListener('reset', (e) => { ${[...(l.assigns ?? []).map((/** @type {any} */ a) => `instance.set(${a[0]}, ${js(a[1])});`), ...(l.prevent ? ['e.preventDefault();'] : [])].join(' ')} }, { once: true });`);
		return [...listeners, `forms[${s.reset}].reset();`].join('\n\t\t');
	}
	const e = `els[${s.el}]`;
	const event = (/** @type {string} */ name) => (s.silent ? '' : ` ${e}.dispatchEvent(new window.Event('${name}', { bubbles: true }));`);
	if ('pick' in s) return (els[s.el].multiple ? `[...${e}.options].forEach((o, i) => (o.selected = ${JSON.stringify(s.pick)}.includes(i)));` : `${e}.selectedIndex = ${s.pick[0] ?? -1};`) + event('change');
	if ('value' in s) return `${e}.value = ${JSON.stringify(s.value)};${event('input')}`;
	if ('checked' in s) return `${e}.checked = ${s.checked};${event('change')}`;
	return `choose(${e}, ${js(s.choose)});${event('change')}`;
}
/** @param {any} s */
const label = (s) =>
	typeof s === 'string' ? s : 'assign' in s ? `v${s.assign} = ${js(s.to)}` : 'reset' in s ? `reset of form ${s.reset}` : 'pick' in s ? `choice of ${JSON.stringify(s.pick)} in ${s.el}` : `${s.silent ? 'edit' : 'event'} on ${s.el}`;

/**
 * @typedef {{ vars: any[], els: any[], steps: any[], transfer?: boolean, dev?: boolean, modes?: string[] }} Case
 * @param {string} name @param {string[]} spec @param {string} description @param {Case} c
 */
function test(name, spec, description, c) {
	const modes = c.modes ?? ['client', 'hydrate'];
	const usesFiles = c.els.some((e) => e.kind === 'files');
	const steps = c.steps;
	// the server output marks the selected options with the `selected` attribute: compared on a client mount only
	const marks = !modes.includes('hydrate');
	const input = { dev: !!c.dev, transfer: !!c.transfer, vars: c.vars, els: c.els.map(forModel), steps };
	/** @type {any[]} */
	const states = JSON.parse(execFileSync(BIN, ['bindings-forms'], { input: JSON.stringify(input), encoding: 'utf8' })).states;
	if (states.some((s) => s.error || s.rejected.length)) throw new Error(`${name}: the model has an error`);
	const settled = (/** @type {number} */ k) => k === 0 || steps[k - 1] === 'tick';
	const expected = states.map((s, k) => ({
		vars: s.vars,
		...(settled(k) ? {
			els: s.els.map((/** @type {any} */ m, /** @type {number} */ i) => {
				const e = c.els[i];
				return e.select ? (marks ? m.options : m.options.map((/** @type {any[]} */ o) => o.slice(0, 2))) : e.kind === 'files' ? m.files : e.kind === 'value' ? m.value : m.checked;
			})
		} : {})
	}));
	const warnings = states.at(-1).warnings;

	const objects = [...new Set([...JSON.stringify([c.vars, c.els, steps]).matchAll(/"obj":(\d+)/g)].map((m) => m[1]))];

	const forms = [...new Set(c.els.map((e) => e.form).filter((f) => f !== undefined))].sort();
	const body = [
		...forms.map((f) => `<form>\n${c.els.filter((e) => e.form === f).map((e) => `\t${element(e)}`).join('\n')}\n</form>`),
		...c.els.filter((e) => e.form === undefined).map(element)
	].join('\n');
	const order = [...forms.flatMap((f) => c.els.filter((e) => e.form === f)), ...c.els.filter((e) => e.form === undefined)];
	if (order.some((e, i) => e !== c.els[i])) throw new Error(`${name}: the controls are not in document order`);

	files.set(`${name}/main.svelte`, `<script>
${objects.length ? `\t// the objects that the test also uses\n\texport const objects = { ${objects.map((n) => `o${n}: { id: ${n} }`).join(', ')} };\n` : ''}${c.vars.map((v, i) => `\tlet v${i} = $state.raw(${js(v)});`).join('\n')}

	export const get = () => [${c.vars.map((_, i) => `v${i}`).join(', ')}];
	export function set(i, v) {
${c.vars.map((_, i) => `\t\tif (i === ${i}) v${i} = v;`).join('\n')}
	}
</script>

${body}
`);

	const helpers = usesFiles ? `// jsdom has no way to make a FileList with files, and no DataTransfer: the property of the input accepts only lists of the test
const fileList = (length, isNew = false) => ({ length, isNew, isFileList: true });
const choose = (e, files) => Object.defineProperty(e, 'files', {
	configurable: true,
	get: () => files,
	set: (v) => { if (v?.isFileList) files = v; }
});
` : '';
	const show = `const show = (v) =>
	v === undefined ? { undefined: true }
	: Array.isArray(v) ? v.map(show)
	: v === null || typeof v !== 'object' ? v
	: 'id' in v ? { obj: v.id }
	: { files: v.length, new: !!v.isNew };`;
	const hasSelect = c.els.some((e) => e.select);
	const kinds = new Set(c.els.map((e) => (e.select ? 'select' : e.kind === 'files' ? 'files' : e.kind === 'value' ? 'value' : 'checked')));
	const read = [
		...(kinds.has('files') ? ["e.type === 'file' ? show(e.files)"] : []),
		...(hasSelect ? [`e.nodeName === 'SELECT' ? [...e.options].map((o) => [o.value, o.selected${marks ? ", o.hasAttribute('selected')" : ''}])`] : []),
		...(kinds.has('checked') && kinds.has('value') ? ["/checkbox|radio/.test(e.type) ? e.checked"] : [])
	];
	const last = kinds.has('value') || !kinds.has('checked') ? 'e.value' : 'e.checked';
	const run = `compare(0, 'mount');
${steps.map((s, k) => `\t\t${stepSource(s, c.els)}\n\t\tcompare(${k + 1}, ${JSON.stringify(`${k + 1}: ${label(s)}`)});`).join('\n')}`;
	const usesForms = steps.some((s) => typeof s === 'object' && 'reset' in s);
	files.set(`${name}/test.js`, `// Generated by tools/lean-packages/${KEY}.js from the Lean model of forms with bound controls
// (formal/lean/SvelteRender/Pkg11Bindings06*.lean, Annex D, \`bindings-forms\`). Do not edit: regenerate.
import { defineTest } from '#harness';

${helpers}${show}

// the variables of the model after the mount and after each step, and the controls after the mount and after each tick${hasSelect ? `\n// (for a select: the value${marks ? ', the selectedness and the selected attribute' : ' and the selectedness'} of each option)` : ''}
const expected = [
${expected.map((s) => `\t${JSON.stringify(s)}`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${JSON.stringify(modes)},${c.dev ? '\n\tcompileOptions: { dev: true },' : ''}${warnings ? `\n\truntimeWarnings: Array(${warnings}).fill('select_multiple_invalid_value'),` : ''}

	async test({ target, assert, ${steps.includes('flush') ? 'flushSync, ' : ''}tick, instance }) {
		const els = target.querySelectorAll('.e');${objects.length ? '\n\t\tconst { objects } = instance;' : ''}${usesForms ? "\n\t\tconst forms = target.querySelectorAll('form');" : ''}
		const compare = (k, label) => {
			const want = expected[k];
			const got = { vars: instance.get().map(show) };
			if (want.els) got.els = [...els].map((e) => ${[...read, last].join(' : ')});
			assert.deepEqual(got, want, \`\${label}: \${JSON.stringify(got)} instead of \${JSON.stringify(want)}\`);
		};
${c.transfer ? `\t\tconst before = Object.getOwnPropertyDescriptor(globalThis, 'DataTransfer');
		globalThis.DataTransfer = class { files = fileList(0, true); };
		try {
		${run}
		} finally {
			delete globalThis.DataTransfer;
			if (before) Object.defineProperty(globalThis, 'DataTransfer', before);
		}` : `\t\t${run}`}
	}
});
`);
}

/* ---------- cases ---------- */

const assign = (/** @type {number} */ b, /** @type {any} */ to) => ({ assign: b, to });
const pick = (/** @type {number} */ el, /** @type {number[]} */ ...ks) => ({ el, pick: ks });
const lit = (/** @type {any} */ x) => ({ lit: x });
const v = (/** @type {number} */ n) => ({ var: n });
const item = { item: true };
/** An option with a value attribute, and without. @param {any} x @param {any} [more] */
const opt = (x, more) => ({ value: lit(x), kids: ['t'], ...more });
const text = (/** @type {any[]} */ kids, /** @type {any} */ more) => ({ kids, ...more });
const reset = (/** @type {number} */ k, /** @type {any[]} */ ...listeners) => ({ reset: k, listeners });

test('option-text', ['bind.select.option-text-value', 'bind.select.options-change'],
	'an option without a value attribute has its text as option value, with its white space stripped and collapsed, unless its content is one expression tag; it is matched and assigned as a String, also when the text changes',
	{
		vars: ['x 1', 'x  1', 'x 1', 1, arr('3 3'), 3],
		els: [
			{ select: true, var: 0, options: [text(['plain']), text(['x ', v(3)]), text([v(3)]), text([v(1)]), text([]), opt('v')] },
			{ select: true, var: 4, multiple: true, options: [text([v(5), ' ', v(5)]), text([v(5)]), text([lit(' '), 'a', lit('\t '), 'b '])] }
		],
		steps: [
			'tick', pick(0, 0), 'tick', pick(0, 2), 'tick', pick(0, 3), 'tick', pick(0, 4), 'tick', pick(1, 0, 1, 2), 'tick',
			assign(3, 2), 'tick', assign(0, 'x 2'), 'tick', assign(0, 2), 'tick', assign(0, '2'), 'tick', pick(0, 1), 'tick'
		]
	});

test('change-single', ['bind.select.change-event'],
	'after a change event a single select assigns the option value of the selected option; without one, that of the first option without the disabled attribute (also in a disabled optgroup); null if there is none',
	{
		vars: ['b', 'b', 'x', 'q'],
		els: [
			{ select: true, var: 0, options: [opt('a', { disabled: true }), opt('b'), opt(3), opt('b')] },
			{ select: true, var: 1, options: [opt('a', { disabled: true }), opt('g', { group: true }), opt('b')] },
			{ select: true, var: 2, options: [opt('x', { disabled: true }), opt('y', { disabled: true })] },
			{ select: true, var: 3, options: [] }
		],
		steps: [
			pick(0, 2), 'tick', pick(0), 'tick', pick(0, 3), 'tick', pick(0, 0), 'tick', pick(1), 'tick', pick(2), 'tick', pick(2, 1), 'tick', pick(3), 'tick'
		]
	});

{
	const o = obj();
	test('multiple', ['bind.select.multiple', 'bind.select.multiple-invalid'],
		'a multiple select selects exactly the options whose value the array includes and assigns a new array in tree order, not in the order of the bound array or of the choice; undefined and null keep the selection, and any other value keeps it and emits the warning in production too',
		{
			vars: [arr('c', 'a', 'none'), 1],
			els: [{ select: true, var: 0, multiple: true, options: [opt('a'), opt(1), { value: lit(o), kids: ['o'] }, opt('c', { group: true }), opt('a'), text(['c'])] }],
			steps: [
				'tick', pick(0, 3, 2, 1), 'tick', assign(0, arr(o)), 'tick', assign(0, arr('1')), 'tick', pick(0, 0), 'tick', assign(0, 'c'), 'tick', assign(0, null), 'tick', pick(0), 'tick',
				assign(0, arr('c', 1)), 'tick', assign(0, UNDEF), 'tick', assign(0, 5), 'tick', assign(0, false), 'tick', assign(0, o), 'tick', assign(0, arr()), 'tick'
			]
		});
}
test('multiple-invalid-initial', ['bind.select.multiple-invalid'],
	'a bound value of a multiple select that is neither nullish nor an array emits the warning at the setup and when the options change, and leaves the selection as the options set it; null does neither',
	{
		dev: true, modes: ['client'],
		vars: ['a', null, arr('a', 'b')],
		els: [0, 1].map((n) => ({ select: true, var: n, multiple: true, options: [{ each: 2, option: { value: item, kids: ['t'] } }, opt('s', { selected: true })] })),
		steps: ['tick', assign(2, arr('b', 'z', 'a')), 'tick', assign(0, arr('z')), 'tick']
	});

test('options-change', ['bind.select.options-change'],
	'when options are inserted, removed or moved, or a value attribute changes, the options that match the current value are selected again, whatever the browser selected meanwhile, and the bound value is not assigned',
	{
		vars: ['c', arr('a', 'b'), arr('b', 'c'), 0, 'w'],
		els: [
			{ select: true, var: 0, options: [{ each: 1, option: { value: item, kids: ['t'] } }, { if: 3, then: [opt('c', { selected: true }), opt('n')] }] },
			{ select: true, var: 2, multiple: true, options: [{ each: 1, option: text([item, lit('')]) }, { value: v(4), kids: ['t'] }] },
			{ select: true, var: 0, size: true, options: [{ each: 1, option: text([item, lit('')], { selected: true }) }] }
		],
		steps: [
			'tick', assign(1, arr('b', 'c', 'a')), 'tick', assign(1, arr('a', 'b')), 'tick', assign(3, 1), 'tick', assign(4, 'c'), 'tick', assign(1, arr('c', 'x')), 'tick', assign(4, 'd'), 'tick',
			assign(1, arr('x', 'b')), assign(0, 'b'), 'tick', pick(0, 0), assign(1, arr('y', 'x')), 'tick', assign(1, arr()), 'tick', assign(3, 0), 'tick', assign(1, arr('b', 'x')), 'tick'
		]
	});

test('default-value', ['bind.select.default-value', 'bind.select.options-change'],
	'a defaultValue attribute marks the options that match it with the selected attribute, also after it or the options change; at the setup a bound value that is not undefined takes precedence, and an undefined one takes the value of the selected option; a later change of the default keeps the selection',
	{
		modes: ['client'],
		vars: ['a', UNDEF, null, UNDEF, arr('a', 'c'), arr('b', 'c'), 'b', arr('a', 'b', 'c'), UNDEF],
		els: [
			{ select: true, var: 0, default: v(6), options: [{ each: 7, option: { value: item, kids: ['t'] } }] },
			{ select: true, var: 1, default: v(6), options: [{ each: 7, option: { value: item, kids: ['t'] } }, opt('b')] },
			{ select: true, var: 2, default: lit('b'), options: [opt('a'), opt('b')] },
			{ select: true, var: 3, default: lit('none'), options: [opt('a', { disabled: true }), opt('b')] },
			{ select: true, var: 4, multiple: true, default: v(5), options: [{ each: 7, option: { value: item, kids: ['t'] } }] },
			{ select: true, var: 8, default: lit('b'), options: [opt('a', { selected: true }), text(['b'])] }
		],
		steps: [
			'tick', assign(6, 'c'), 'tick', assign(5, arr('a')), 'tick', assign(7, arr('c', 'd', 'a')), 'tick', assign(6, 'd'), 'tick', assign(5, null), 'tick', assign(0, UNDEF), 'tick',
			assign(6, 'none'), 'tick'
		]
	});

test('reset-select', ['bind.select.form-reset'],
	'on a form reset a select assigns the value read for the options with the selected attribute: the first one, else the first option without the disabled attribute, else null; an array of all of them in tree order for multiple; the selects of other forms are left alone',
	{
		modes: ['client'],
		vars: ['a', 'a', 'x', arr('a'), arr('a'), 'a', 'b', 'c'],
		els: [
			{ select: true, form: 0, var: 0, default: v(6), options: [opt('a'), opt('b'), opt('c')] },
			{ select: true, form: 0, var: 1, options: [opt('d', { disabled: true }), opt('g', { group: true }), opt('b'), opt('a')] },
			{ select: true, form: 0, var: 2, options: [opt('x', { disabled: true })] },
			{ select: true, form: 0, var: 3, multiple: true, options: [opt('b', { selected: true }), opt('a'), text(['c'], { selected: true })] },
			{ select: true, form: 0, var: 4, multiple: true, options: [opt('a')] },
			{ select: true, form: 1, var: 5, default: lit('b'), options: [opt('a'), opt('b')] },
			{ select: true, form: 1, var: 7, options: [opt('a', { selected: true }), opt('b', { selected: true }), opt('c')] }
		],
		steps: ['tick', reset(0), 'tick', pick(0, 2), pick(3, 1), 'tick', assign(6, 'a'), 'tick', reset(0), 'tick', reset(1), 'tick', reset(0), assign(0, 'c'), 'tick']
	});

const inputs = [
	{ kind: 'value', type: 'text', form: 0, var: 0, defaultValue: 'd' },
	{ kind: 'value', type: 'text', form: 0, var: 1 },
	{ kind: 'value', type: 'number', form: 0, var: 2, defaultValue: '7' },
	{ kind: 'value', type: 'number', form: 0, var: 3 },
	{ kind: 'value', type: 'textarea', form: 0, var: 4, kids: ['child'] },
	{ kind: 'checked', type: 'checkbox', form: 0, var: 5, defaultChecked: true },
	{ kind: 'checked', type: 'checkbox', form: 0, var: 6 },
	{ kind: 'group', type: 'radio', group: 0, name: 'r', gv: 'a', form: 0, var: 7, defaultChecked: true },
	{ kind: 'group', type: 'radio', group: 0, name: 'r', gv: 'b', form: 0, var: 7 },
	{ kind: 'group', type: 'checkbox', group: 1, gv: 'a', form: 0, var: 8, defaultChecked: true },
	{ kind: 'group', type: 'checkbox', group: 1, gv: 'b', form: 0, var: 8 },
	{ kind: 'value', type: 'text', form: 1, var: 9, defaultValue: 'other' }
];
const values = () => ['a', 'b', 1, 2, 't', false, true, 'b', arr('b'), 'z'];
test('reset-inputs', ['bind.value.form-reset', 'bind.checked.form-reset', 'bind.group.form-reset'],
	'on a form reset, inputs and textareas assign their default value, converted, and checkboxes their default checkedness; a radio group assigns null and a checkbox group a new empty array, whatever the default checkedness, also when the bound value is an empty array already; the inputs of another form are left alone',
	{
		modes: ['client'],
		vars: values(), els: inputs,
		steps: [
			'tick', { el: 0, value: 'typed' }, { el: 3, value: '9' }, { el: 5, checked: true }, { el: 9, checked: true }, 'tick', reset(0), 'tick', reset(0), 'tick',
			{ el: 8, checked: true }, assign(2, 5), 'tick', reset(0), 'tick', reset(1), 'tick'
		]
	});
test('reset-pending-options', ['bind.form-reset.pending-flush', 'bind.select.form-reset'],
	'the program assigns state and resets a form in the same task: the flush that is due comes first, so the reset handlers see the option values, options and default values of the new state',
	{
		modes: ['client'],
		vars: ['a', 'a', arr('a'), 'v1', 'b', 'w'],
		els: [
			{ select: true, form: 0, var: 0, options: [{ value: v(3), kids: ['t'] }, opt('b')] },
			{ select: true, form: 0, var: 1, options: [opt('a'), { value: v(4), kids: ['t'], selected: true }] },
			{ select: true, form: 0, var: 2, multiple: true, options: [{ value: v(5), kids: ['t'], selected: true }, opt('a')] }
		],
		steps: ['tick', assign(3, 'v2'), assign(4, 'c'), assign(5, 'w2'), reset(0), 'tick', assign(3, 'v3'), reset(0, { assigns: [[1, 'c']] }), 'tick', reset(0), 'tick']
	});
test('reset-pending', ['bind.value.form-reset', 'bind.checked.form-reset', 'bind.group.form-reset', 'bind.form-reset.pending-flush'],
	'a form reset directly after edits, choices and assignments that have not been flushed: each binding assigns its reset value all the same, also when the listeners of the reset event assign the bound values',
	{
		modes: ['client'],
		vars: values(), els: inputs,
		steps: [
			'tick', { el: 0, value: 'typed' }, { el: 5, checked: false }, { el: 7, checked: true }, { el: 9, checked: true }, assign(2, 5), assign(4, 'x'), reset(0), 'tick',
			{ el: 1, value: 'u', silent: true }, assign(0, null), assign(6, 1), reset(0, { assigns: [[1, 'l'], [5, false], [7, 'b'], [8, arr('b')]] }), 'tick',
			reset(0), { el: 0, value: 'after' }, 'tick'
		]
	});
test('reset-canceled', ['bind.form-reset.canceled', 'bind.value.form-reset', 'bind.checked.form-reset'],
	'when any listener of the reset event prevents its default action, whether it is called first or last, the bound values and the controls stay as they are, except for what the listeners assign; otherwise the reset handlers run after the listeners',
	{
		modes: ['client'],
		vars: [...values(), 'a'], els: [...inputs.slice(0, 11), { select: true, form: 0, var: 10, options: [opt('b'), opt('a')] }, inputs[11]],
		steps: [
			'tick', reset(0, { prevent: true }, {}), 'tick', reset(0, {}, { prevent: true }), 'tick', reset(0, { assigns: [[0, 'l']] }, { prevent: true, assigns: [[8, arr('a')]] }), 'tick',
			reset(0, { assigns: [[0, 'x'], [9, 'y']] }), 'tick'
		]
	});

const fileInputs = [{ kind: 'files', type: 'file', form: 0, var: 0 }, { kind: 'files', type: 'file', form: 0, var: 1 }];
test('reset-files', ['bind.files.form-reset'],
	'on a form reset, an input with bind:files gets a new empty FileList from DataTransfer, not the one that the binding holds already, and the binding assigns it',
	{
		modes: ['client'], transfer: true, vars: [null, null], els: fileInputs,
		steps: [{ el: 0, choose: list(2) }, { el: 1, choose: list(0) }, 'flush', reset(0), 'tick', { el: 0, choose: list(3) }, 'flush', reset(0, { prevent: true }), 'flush']
	});
test('reset-files-no-transfer', ['bind.files.form-reset'],
	'without DataTransfer in the host, the binding assigns the files of the input after the reset',
	{ modes: ['client'], vars: [UNDEF], els: fileInputs.slice(0, 1), steps: [reset(0), 'tick'] });

/* ---------- write or compare ---------- */

/** @param {string} dir @returns {string[]} */
const listFiles = (dir) => fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((f) => f.isFile()).map((f) => path.relative(dir, path.join(f.parentPath, f.name))) : [];

if (check) {
	const problems = [];
	for (const [file, content] of files) {
		const p = path.join(OUT, file);
		if (!fs.existsSync(p)) problems.push(`missing: ${file}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${file}`);
	}
	for (const file of listFiles(OUT)) if (!files.has(file)) problems.push(`extra: ${file}`);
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
