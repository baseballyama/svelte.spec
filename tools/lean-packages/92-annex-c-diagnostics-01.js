#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-92-annex-c-diagnostics-01) for the
 * per-attribute rules of the accessibility diagnostics (sec-a11y-per-attribute,
 * sec-a11y-role-property-checks, a11y.attr.dynamic) from the Lean model
 * (formal/lean/SvelteStatic/A11y.lean, `svelte-model a11y`, the function that the theorems of
 * SvelteStatic/Pkg92AnnexCDiagnostics01.lean are about):
 *
 * - invisible-*: `aria-*` and `role` attributes on the invisible elements and on others
 *   (a11y.aria-attributes, a11y.misplaced-role);
 * - unknown-*: names that start with `aria-` (a11y.unknown-aria-attribute);
 * - hidden-*: `aria-hidden` on headings and others (a11y.hidden);
 * - activedescendant-*: elements of every interactivity (a11y.aria-activedescendant);
 * - type-*: for each value type, the attributes of the type with values at the edges of the
 *   conversions: white space, character references, numeric literals, tokens (a11y.aria-type.*);
 * - accesskey-*, scope-*, tabindex-* (a11y.accesskey, a11y.misplaced-scope,
 *   a11y.positive-tabindex);
 * - explicit-*: every ARIA role with all 51 ARIA attributes, the supported and the unsupported ones
 *   in different tests, for each row of the table of sec-a11y-supported-properties
 *   (a11y.supports-props.explicit);
 * - implicit-*: every element and `input` type with an implicit role with all 51 ARIA attributes
 *   (a11y.supports-props.implicit);
 * - dynamic-*: the same elements with several forms of dynamic values (a11y.attr.dynamic). The
 *   script fails if the model does not give the same warnings for all forms.
 *
 * The abstract syntax is the one that the model constructs from its own parse of the source text;
 * the answers of the oracle `JsText` are computed by tools/lean-check/a11y.js. A test compares the
 * multiset of the codes of the component, which does not say which element is reported. So the
 * elements of a case for which the model gives a warning of the requirement and the others are in
 * different tests, `*-reported` and `*-accepted`: with no warning in the second and the greatest
 * possible number in the first, the counts determine the answer for every element. The tables of roles, attributes and elements are read
 * from formal/lean/SvelteStatic/A11yTables.lean; only which inputs exist depends on them.
 *
 *   node tools/lean-packages/92-annex-c-diagnostics-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { a11yInputs, a11yExtras, runA11y } from '../lean-check/a11y.js';
import { BIN } from '../lean-syntax/front.js';

const KEY = '92-annex-c-diagnostics-01';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, `tests/suite/90-formal-pkg-${KEY}`);
const check = process.argv.includes('--check');

// ---- the tables -------------------------------------------------------------------------------
const tables = fs.readFileSync(path.join(ROOT, 'formal/lean/SvelteStatic/A11yTables.lean'), 'utf8');
/** The text of a definition of the tables. @param {string} name */
const def = (name) => {
	const start = tables.indexOf(`def ${name} :`);
	if (start < 0) throw new Error(`A11yTables.lean has no ${name}`);
	const body = tables.slice(tables.indexOf(':=', start) + 2);
	return body.slice(0, body.search(/\n\n|\n(?:def|\/--)/));
};
/** @param {string} text @returns {string[]} */
const strings = (text) => [...text.matchAll(/"([^"]*)"/g)].map((m) => m[1]);
/** @type {Array<{ name: string, type: string }>} */
const ARIA = [...def('ariaAttributes').matchAll(/\("(aria-[a-z]+)", \.([a-z]+),/g)].map((m) => ({ name: m[1], type: m[2] }));
if (ARIA.length !== 51) throw new Error(`${ARIA.length} ARIA attributes`);
/** The roles of each row of sec-a11y-supported-properties. */
const ROW_PROPS = [...def('supportedRows').matchAll(/\(\[([^\]]*)\],\s*\[([^\]]*)\]\)/g)].map((m) => ({ roles: strings(m[1]), props: strings(m[2]) }));
const ROWS = ROW_PROPS.map((x) => x.roles);
if (ROWS.flat().length !== 139) throw new Error(`${ROWS.flat().length} roles`);
const GLOBAL = strings(def('globalAriaProperties'));
/** The supported properties of a role (sec-a11y-supported-properties). @param {string} role */
const supported = (role) => new Set(role === 'none' || role === 'doc-pullquote' ? [] : [...GLOBAL, .../** @type {any} */ (ROW_PROPS.find((x) => x.roles.includes(role))).props]);
/** @param {string} name @returns {Map<string, string>} */
const pairs = (name) => new Map([...def(name).matchAll(/\("([a-z0-9]+)", "([a-z]+)"\)/g)].map((m) => [m[1], m[2]]));
const ELEMENT_ROLE = pairs('elementRoles');
const INPUT_ROLE = pairs('inputTypeRoles');
const ELEMENTS = [...ELEMENT_ROLE.keys()];
if (ELEMENTS.length < 40) throw new Error(`${ELEMENTS.length} elements with an implicit role`);
/** The allowed tokens of all the ARIA attributes (sec-a11y-aria-attributes). */
const ALLOWED = [...new Set([...def('ariaAttributes').matchAll(/, \[([^\]]*)\]\)/g)].flatMap((m) => strings(m[1])))].sort();
/** The tag names of the tables of sec-a11y-interactivity and sec-a11y-implicit-roles, and others. */
const TAGS = [...new Set([...strings(def('interactiveElements')), ...strings(def('nonInteractiveElements')), ...ELEMENTS, 'meta', 'script', 'style', 'div', 'span', 'section', 'header', 'b', 'i', 'big', 'small', 'cite', 'data', 'hgroup', 'h7', 'iframe', 'kbd', 'map', 'object', 'picture', 'q', 'rp', 'rt', 's', 'samp', 'search', 'source', 'template', 'track', 'u', 'var', 'wbr', 'svg', 'g', 'path', 'mrow', 'marker', 'H1', 'my-element', 'svelte:element'])].sort();

// ---- the cases --------------------------------------------------------------------------------
/** @typedef {{ name: string, source: string, lines: string[], spec: string[], description: string, same?: string, count?: number }} Case */
/** @type {Case[]} */
const cases = [];
const SCRIPT = '<script>\n\tlet { x, tag, rest } = $props();\n\tfunction f() {}\n</script>\n\n';
const VOID = new Set(['area', 'br', 'embed', 'hr', 'img', 'input', 'link', 'meta', 'source', 'track', 'wbr']);
/** Tag names whose content may not contain text (node_invalid_placement). */
const EMPTY = new Set(['html', 'table', 'tbody', 'tfoot', 'thead', 'tr', 'datalist', 'script', 'style']);
/** @param {string} tag @param {string} attrs */
const el = (tag, attrs) => {
	const a = attrs && ` ${attrs}`;
	if (tag === 'svelte:element') return `<svelte:element this={tag}${a}>x</svelte:element>`;
	// a `script` or `style` element at the top level is not a regular element
	if (tag === 'script' || tag === 'style') return `<div><${tag}${a}></${tag}></div>`;
	if (VOID.has(tag)) return `<${tag}${a}>`;
	return `<${tag}${a}>${EMPTY.has(tag) ? '' : 'x'}</${tag}>`;
};
/** @param {string[]} lines */
const source = (lines) => SCRIPT + lines.join('\n') + '\n';
/** A case with the exact number `count` of warnings of its requirements, or whose elements are split
 * by the answer of the model when `count` is not given.
 * @param {string} name @param {string[]} spec @param {string} description @param {string[]} lines @param {string} [same] @param {number} [count] */
const add = (name, spec, description, lines, same, count) => cases.push({ name, spec, description, lines, source: source(lines), same, count });
/** The same attributes on every element of TAGS. @param {string} tag @param {string} attrs */
const bare = (tag, attrs) => (VOID.has(tag) || tag === 'script' || tag === 'style' ? el(tag, attrs) : tag === 'svelte:element' ? `<svelte:element this={tag} ${attrs}></svelte:element>` : `<${tag} ${attrs}></${tag}>`);

// a11y.aria-attributes, a11y.misplaced-role
for (const tag of ['meta', 'html', 'script', 'style', 'div', 'svelte:element', 'link'])
	add(
		`invisible-${tag.replace(':', '-')}`,
		['a11y.aria-attributes', 'a11y.misplaced-role'],
		`aria-* and role attributes on ${tag}`,
		['aria-busy="true"', 'ARIA-Busy="true" aria-atomic="false"', 'aria-busy={x}', 'aria-nope="a"', 'aria="a" ariabusy="b"', 'role={x}', 'ROLE="none"', 'role'].map((a) => el(tag, (tag === 'html' ? 'lang="en" ' : '') + a))
	);

add('invisible-all-aria', ['a11y.aria-attributes'], 'an ARIA attribute on every element', TAGS.map((t) => bare(t, 'aria-busy="true"')));
add('invisible-all-role', ['a11y.misplaced-role'], 'a dynamic role on every element', TAGS.map((t) => bare(t, 'role={x}')));

// a11y.unknown-aria-attribute
add('unknown-all-known', ['a11y.unknown-aria-attribute'], 'the 51 ARIA attributes, in lower and in upper case', ARIA.flatMap(({ name }) => [el('div', `${name}={x}`), el('div', `${name.toUpperCase()}={x}`)]));
add('unknown-all-misspelt', ['a11y.unknown-aria-attribute'], 'the 51 ARIA attributes without their last letter and with one more', ARIA.flatMap(({ name }) => [el('div', `${name.slice(0, -1)}={x}`), el('div', `${name}s={x}`)]));
add(
	'unknown-names',
	['a11y.unknown-aria-attribute'],
	'names that start with aria-, and names that do not',
	['aria-="a"', 'aria-labeledby="a"', 'aria-label-="a"', 'aria-aria-label="a"', 'ARIA-NOPE="a"', 'aria-nope={x}', 'aria-nope', 'aria-labe\u017F="a"', 'aria-\u212Aeyshortcuts="a"', 'aria="a"', 'arialabel="a"', 'data-aria-nope="a"', 'aria_label="a"', 'aria-constructor="a"', 'aria-nope="a" aria-nah="b"', 'aria-\u0131nvalid="true"'].map((a) => el('div', a))
);
add('unknown-svelte-element', ['a11y.unknown-aria-attribute'], 'unknown ARIA attributes on svelte:element and a custom element', [el('svelte:element', 'aria-nope="a"'), el('my-element', 'aria-nope="a" aria-nah'), el('svelte:element', 'aria-label="a"')]);

// a11y.hidden
for (const tag of ['h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'h7', 'hgroup', 'svelte:element'])
	add(
		`hidden-${tag.replace(':', '-')}`,
		['a11y.hidden'],
		`aria-hidden with every kind of value on ${tag}`,
		['aria-hidden="true"', 'aria-hidden="false"', 'aria-hidden', 'aria-hidden=""', 'aria-hidden={x}', 'aria-hidden="a{x}"', 'ARIA-HIDDEN="true"', 'aria-hide={x}', 'hidden'].map((a) => el(tag, a))
	);

add('hidden-all', ['a11y.hidden'], 'aria-hidden on every element', TAGS.map((t) => bare(t, 'aria-hidden="false"')));

// a11y.aria-activedescendant
add('activedescendant-all', ['a11y.aria-activedescendant'], 'aria-activedescendant on every element', TAGS.map((t) => bare(t, 'aria-activedescendant={x}')));
for (const [tag, base] of [['div', ''], ['ul', ''], ['section', 'aria-label="l"'], ['a', ''], ['a', 'href="/"'], ['area', 'alt="a" href={x}'], ['area', 'alt="a"'], ['input', ''], ['td', ''], ['p', ''], ['my-element', ''], ['svelte:element', '']])
	add(
		`activedescendant-${tag.replace(':', '-')}${base ? '-' + base.replace(/[^a-z]+/g, '-').replace(/-$/, '') : ''}`,
		['a11y.aria-activedescendant'],
		`aria-activedescendant on ${tag}${base && ` with ${base}`}`,
		['aria-activedescendant="a"', 'aria-activedescendant={x}', 'ARIA-ACTIVEDESCENDANT="a"', 'aria-activedescendant="a" tabindex="0"', 'aria-activedescendant="a" tabindex={x}', 'aria-activedescendant="a" TABINDEX="0"', 'aria-activedescendant="a" {...rest}', 'aria-activedescendant="a" onclick={f} onkeydown={f}'].map((a) => el(tag, `${base ? base + ' ' : ''}${a}`))
	);

// a11y.aria-type.*
const NUMBERS = ['', ' ', '\t\n', '0', '-0', '+3', '.5', '5.', '2.0', '1.5', '1e2', '1e-2', '1e400', '-Infinity', 'Infinity', 'infinity', 'NaN', ' 0x1F ', '0b11', '0o17', '-0x1', '1_000', '1n', '1,5', '1 2', '\u00A07\u00A0', '\uFEFF7', '\u0667', '&#52;2', '9007199254740993', 'abc', 'true'];
const WORDS = ['', ' ', '\t', '\u00A0', 'true', 'false', 'mixed', 'True', 'FALSE', 'Mixed', 'true ', ' true', '&#116;rue', '0', '1', 'undefined', 'null', 'a b'];
const TOKENS = ['', ' ', 'page', 'PAGE', ' page', 'page ', 'page step', 'none', 'None', 'other', 'undefined', 'horizontal', 'HORIZONTAL', 'false', 'True', 'grammar', 'off', 'POLITE', 'both', 'I\u0130nline', 'men\u00FC', 'listbo&#120;', 'lin&#x212A;'];
const LISTS = ['', ' ', 'copy', 'COPY', 'copy copy', ' copy', 'copy ', 'copy\tmove', 'copy\n\n\tmove', 'copy\u00A0move', 'copy\u3000LINK', 'copy\u200Bmove', 'copy,move', 'text', 'additions text', 'additions\u2028text', 'all removals', 'text nope', 'lin\u212A', 'none execute popup'];
/** @type {Array<[string, string, string[]]>} */
const TYPES = [
	['id', 'string', WORDS],
	['string', 'string', WORDS],
	['idlist', 'idlist', WORDS],
	['boolean', 'boolean', WORDS],
	['tristate', 'tristate', WORDS],
	['number', 'number', NUMBERS],
	['integer', 'integer', NUMBERS],
	// every token that some attribute allows, so that the list of each attribute is determined
	['token', 'token', [...new Set([...TOKENS, ...ALLOWED])]],
	['tokenlist', 'tokenlist', [...new Set([...LISTS, ...ALLOWED])]]
];
for (const [type, req, values] of TYPES)
	for (const { name } of ARIA.filter((a) => a.type === type)) {
		const host = name === 'aria-activedescendant' ? 'svelte:element' : 'div';
		add(
			`type-${type}-${name.slice(5)}`,
			[`a11y.aria-type.${req}`],
			`the attribute ${name} (type ${type}) with values at the edges of the type`,
			[...values.map((v) => el(host, `${name}="${v}"`)), el(host, name), el(host, `${name}=''`), el(host, `${name}=true`), el(host, `${name.toUpperCase()}="nope"`), el(host, `${name}={''}`), el(host, `${name}="{x}"`)]
		);
	}

// a11y.accesskey, a11y.misplaced-scope, a11y.positive-tabindex
const HOSTS = ['div', 'button', 'th', 'td', 'svelte:element', 'my-element'];
for (const tag of HOSTS) {
	const id = tag.replace(':', '-');
	const base = tag === 'button' ? 'title="t" ' : '';
	add(`accesskey-${id}`, ['a11y.accesskey'], `accesskey on ${tag}`, ['accesskey="k"', 'accesskey', 'accesskey=""', 'accesskey={x}', 'AccessKey="k"', 'access-key="k"', 'data-accesskey="k"', 'accesskey="k" {...rest}'].map((a) => el(tag, base + a)));
	add(`scope-${id}`, ['a11y.misplaced-scope'], `scope on ${tag}`, ['scope="row"', 'scope', 'scope=""', 'scope={x}', 'SCOPE="col"', 'scoped', 'scope="col" {...rest}'].map((a) => el(tag, base + a)));
}
for (const tag of ['button', 'input', 'svelte:element'])
	add(`tabindex-${tag.replace(':', '-')}`, ['a11y.positive-tabindex'], `tabindex with numbers of every form on ${tag}`, [...NUMBERS.map((v) => `tabindex="${v}"`), 'tabindex', 'tabindex=1', 'tabindex={1}', 'tabindex={x}', 'tabindex="{1}"', 'tabindex="1{x}"', 'TabIndex="1"', 'TABINDEX', 'tab-index="1"'].map((a) => el(tag, (tag === 'button' ? 'title="t" ' : '') + a)));

add('scope-all', ['a11y.misplaced-scope'], 'scope on every element', TAGS.map((t) => bare(t, 'scope="col"')));

// a11y.supports-props.*: all the ARIA attributes, each with a valid value
/** @type {Record<string, string>} */
const VALID = { id: 'a', string: 'a', idlist: 'a', boolean: 'true', tristate: 'mixed', number: '1', integer: '1' };
/** @type {Record<string, string>} */
const TOKEN = { 'aria-autocomplete': 'none', 'aria-current': 'page', 'aria-dropeffect': 'none', 'aria-haspopup': 'menu', 'aria-invalid': 'false', 'aria-live': 'off', 'aria-orientation': 'vertical', 'aria-relevant': 'all', 'aria-sort': 'none' };
/** The ARIA attributes whose names satisfy `f`. @param {(name: string) => boolean} f */
const some = (f) => ARIA.filter(({ name }) => f(name)).map(({ name, type }) => `${name}="${VALID[type] ?? TOKEN[name]}"`).join(' ');
/** Lists of at most 8 elements (the front end is slow for long source texts).
 * @template T @param {T[]} l @returns {T[][]} */
const chunks = (l) => Array.from({ length: Math.ceil(l.length / 8) }, (_, i) => l.slice(8 * i, 8 * i + 8));
/** Two tests: elements `[tag, attrs, role]` with the attributes that their role supports, and with
 * the others. An element without a role (null) has all the attributes in the first.
 * @param {string} name @param {string[]} spec @param {string} description @param {Array<[string, string, string | null]>} hosts */
const addProps = (name, spec, description, hosts) => {
	if (hosts.length > 8) return chunks(hosts).forEach((h, i) => addProps(`${name}-${i}`, spec, description, h));
	const all = ARIA.map((a) => a.name);
	const ok = hosts.filter(([, , role]) => role === null || supported(role).size);
	if (ok.length) add(`${name}-accepted`, spec, `${description}: the supported ones`, ok.map(([t, a, role]) => el(t, `${a} ${some((n) => role === null || supported(role).has(n))}`.trim())), undefined, 0);
	const bad = hosts.flatMap(([t, a, role]) => (role === null ? [] : [{ t, a, names: all.filter((n) => !supported(role).has(n)) }]));
	if (bad.length) add(`${name}-reported`, spec, `${description}: the unsupported ones`, bad.map(({ t, a, names }) => el(t, `${a} ${some((n) => names.includes(n))}`.trim())), undefined, bad.reduce((n, b) => n + b.names.length, 0));
};
ROWS.forEach((roles, i) => addProps(`explicit-${String(i).padStart(2, '0')}-${roles[0]}`, ['a11y.supports-props.explicit'], `all the ARIA attributes with the roles ${roles.join(', ')}`, roles.map((r) => ['div', `role="${r}"`, r])));
add(
	'explicit-forms',
	['a11y.supports-props.explicit'],
	'forms of role and of the names of ARIA attributes',
	['role="switch checkbox" aria-sort="none"', 'role="bogus link" aria-sort="none"', 'role="LINK" aria-sort="none"', 'role="widget link" aria-sort="none"', 'role="widget" aria-sort="none"', 'role=" widget" aria-sort="none"', 'role="" aria-sort="none"', 'role aria-sort="none"', 'role={x} aria-sort="none"', 'ROLE="link" aria-sort="none"', 'role="link" ARIA-SORT="none"', 'role="link" aria-sort={x}', 'role="link" aria-sort', 'role="link" aria-sort="none" {...rest}', 'role="link" aria-nope="a"', 'role="none" aria-label="a" aria-sort="none"'].flatMap((a) => [el('div', a), el('li', a), el('svelte:element', a)])
);
for (const [tag, role] of ELEMENT_ROLE) {
	addProps(`implicit-${tag}`, ['a11y.supports-props.implicit'], `all the ARIA attributes on ${tag}`, [[tag, '', role]]);
	add(`implicit-${tag}-forms`, ['a11y.supports-props.implicit'], `forms of ARIA attributes on ${tag}`, [el(tag, 'aria-sort={x}'), el(tag, 'ARIA-CHECKED="true"'), el(tag, 'aria-level="1"'), el(tag, 'aria-label="a" {...rest}'), el(tag, 'aria-sort {...rest}'), el(tag, 'role={x} aria-sort="none"')]);
}
for (const type of ['button', 'image', 'reset', 'submit', 'checkbox', 'radio', 'range', 'number', 'email', 'tel', 'text', 'url', 'search', 'hidden', '', 'TEXT'])
	addProps(`implicit-input-${type === '' ? 'empty' : type === 'TEXT' ? 'upper-case' : type}`, ['a11y.supports-props.implicit'], `all the ARIA attributes on input with the type ${JSON.stringify(type)}`, [
		['input', `type="${type}"`, INPUT_ROLE.get(type) ?? null],
		['input', `type="${type}" list="l"`, ['email', 'search', 'tel', 'text', 'url'].includes(type) ? 'combobox' : (INPUT_ROLE.get(type) ?? null)]
	]);
// the matcher of the grammar takes exponential time in the number of attributes of a nested script or style
add('implicit-none-raw', ['a11y.supports-props.implicit'], 'ARIA attributes on script and style', ['script', 'style'].flatMap((t) => ['aria-sort="none" aria-level="1"', 'aria-checked="true"'].map((a) => el(t, a))), undefined, 0);
chunks(TAGS.filter((t) => !ELEMENT_ROLE.has(t) && t !== 'script' && t !== 'style')).forEach((tags, i) => add(`implicit-none-${i}`, ['a11y.supports-props.implicit'], `all the ARIA attributes on elements without an implicit role: ${tags.join(', ')}`, tags.map((t) => bare(t, some(() => true))), undefined, 0));
add('implicit-input-type', ['a11y.supports-props.implicit'], 'input elements whose type has no static text', ['type', 'type={x}', 'TYPE="text"', 'type="text"'].map((a) => el('input', `${a} aria-sort="none"`)));
for (const type of ['command', 'checkbox', 'radio', 'text', ''])
	addProps(`implicit-menuitem-${type || 'empty'}`, ['a11y.supports-props.implicit'], `all the ARIA attributes on menuitem with the type ${JSON.stringify(type)}`, [['menuitem', `type="${type}"`, { command: 'menuitem', checkbox: 'menuitemcheckbox', radio: 'menuitemradio' }[type] ?? null]]);

// a11y.attr.dynamic: every attribute of the rules, with each form of a dynamic value
/** @type {Array<[string, string]>} */
const FORMS = [
	['expression', '{x}'],
	['literal', "{'true'}"],
	['quoted', '"{x}"'],
	['text-first', '"javascript:{x}"'],
	['text-last', "'{x} photo'"],
	['two', '"{x}{x}"']
];
for (const [key, v] of FORMS)
	add(
		`dynamic-${key}`,
		['a11y.attr.dynamic'],
		`every attribute whose value a rule reads, with a dynamic value (${key})`,
		[
			...ARIA.map(({ name }) => el('div', `${name}=${v}`)),
			...['button', 'li', 'svelte:element'].map((t) => el(t, `title="t" tabindex=${v}`)),
			...['div', 'button', 'li', 'svelte:element'].map((t) => el(t, `title="t" role=${v} onclick={f} aria-sort="none"`)),
			el('input', `type="text" autocomplete=${v}`),
			el('input', `type=${v} autocomplete="nope" aria-sort="none"`),
			el('a', `href=${v}`),
			el('a', `xlink:href=${v}`),
			el('a', `id=${v}`),
			el('a', `name=${v}`),
			el('a', `aria-disabled=${v}`),
			el('img', `alt=${v}`),
			el('img', `alt="photo" aria-hidden=${v}`),
			el('img', `src=${v}`),
			`<button aria-hidden=${v}></button>`,
			`<button inert=${v}></button>`,
			`<video src=${v}><track kind=${v}></video>`,
			`<video src="a" muted=${v}></video>`,
			el('div', `onclick={f} aria-hidden=${v}`),
			el('div', `role="button" onclick={f} onkeydown={f} disabled=${v}`),
			el('th', `scope=${v} role="rowheader"`)
		],
		'dynamic'
	);

// ---- the model --------------------------------------------------------------------------------
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');
/** The answers of `a11y` for source texts. @param {string[]} sources @returns {Promise<any[]>} */
const answers = async (sources) => {
	const inputs = await a11yInputs(sources.map((source) => ({ source })));
	inputs.forEach((x, i) => {
		if (!x) throw new Error(`the model rejects the source text ${sources[i]}`);
	});
	const outs = runA11y(BIN, inputs.map((x) => ({ .../** @type {any} */ (x), ...a11yExtras(/** @type {any} */ (x).component) })), ROOT);
	outs.forEach((/** @type {any} */ r, /** @type {number} */ i) => {
		if (r.error) throw new Error(`${r.error}: ${sources[i]}`);
	});
	return outs;
};
/** The number of warnings of the requirements of a case. @param {any} r @param {string[]} spec */
const countOf = (r, spec) => r.warnings.filter((/** @type {any} */ w) => spec.includes(w.rule)).length;

// split the cases by the answer for each element alone
const elements = [...new Set(cases.flatMap((c) => (c.same || c.count !== undefined ? [] : c.lines)))];
const alone = new Map((await answers(elements.map((l) => source([l])))).map((r, i) => [elements[i], r]));
for (const c of cases.splice(0)) {
	if (c.same || c.count !== undefined) {
		cases.push(c);
		continue;
	}
	const n = (/** @type {string} */ l) => countOf(alone.get(l), c.spec);
	const reported = c.lines.filter((l) => n(l) > 0);
	const accepted = c.lines.filter((l) => n(l) === 0);
	const total = reported.reduce((k, l) => k + n(l), 0);
	if (!reported.length || !accepted.length) add(c.name, c.spec, c.description, c.lines, undefined, total);
	else {
		add(`${c.name}-accepted`, c.spec, `${c.description}: the elements that are not reported`, accepted, undefined, 0);
		add(`${c.name}-reported`, c.spec, `${c.description}: the elements that are reported`, reported, undefined, total);
	}
}
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two tests have the same name');
const outs = await answers(cases.map((c) => c.source));

/** The requirements that the package covers: each must be cited by a test with its warning. */
const REQS = ['a11y.aria-attributes', 'a11y.unknown-aria-attribute', 'a11y.hidden', 'a11y.aria-activedescendant', ...['string', 'number', 'boolean', 'idlist', 'integer', 'token', 'tokenlist', 'tristate'].map((t) => `a11y.aria-type.${t}`), 'a11y.misplaced-role', 'a11y.accesskey', 'a11y.misplaced-scope', 'a11y.positive-tabindex', 'a11y.supports-props.explicit', 'a11y.supports-props.implicit'];
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, string>} */
const groups = {};
/** @type {Set<string>} */
const emitted = new Set();
let warnTests = 0;
cases.forEach((c, i) => {
	const r = outs[i];
	if (c.count !== undefined && countOf(r, c.spec) !== c.count) throw new Error(`${c.name}: ${countOf(r, c.spec)} warnings of ${c.spec}, not ${c.count}`);
	/** @type {string[]} */
	const codes = r.warnings.map((/** @type {any} */ w) => w.code).sort();
	/** @type {string[]} */
	const rules = r.warnings.map((/** @type {any} */ w) => w.rule);
	rules.forEach((x) => emitted.add(x));
	if (c.same) {
		// elementWarnings_dynamic: the form of a dynamic value does not matter
		const all = JSON.stringify(rules);
		if ((groups[c.same] ??= all) !== all) throw new Error(`${c.name}: the warnings differ from those of the other forms`);
	}
	if (codes.length) warnTests++;
	const spec = [...new Set([...c.spec, ...rules])].sort();
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		[
			`// Generated by tools/lean-packages/${KEY}.js from the Lean model of the accessibility`,
			`// diagnostics (formal/lean/SvelteStatic/A11y.lean, Annex D, \`a11y\`; mode ${r.mode}). Do not edit: regenerate.`,
			"import { defineTest } from '#harness';",
			'',
			'export default defineTest({',
			`\tspec: ${JSON.stringify(spec)},`,
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},`,
			`\tkind: '${codes.length ? 'compile-warning' : 'compile'}',`,
			`\twarnings: ${JSON.stringify(codes)}`,
			'});',
			''
		].join('\n')
	);
});
for (const r of REQS) if (!emitted.has(r)) throw new Error(`no test has a warning of ${r}`);

// ---- the files --------------------------------------------------------------------------------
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
	console.log(`90-formal-pkg-${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`90-formal-pkg-${KEY}: ${cases.length} tests, ${warnTests} compile-warning, ${cases.length - warnTests} compile`);
}
