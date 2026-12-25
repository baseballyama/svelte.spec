#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-92-annex-c-diagnostics-02) for the rules on
 * the tokens of the `role` attribute, the effective role and the closest element ancestor of the
 * accessibility diagnostics (sec-a11y-role-checks, sec-a11y-effectiverole,
 * sec-a11y-closestancestor) from the Lean model (formal/lean/SvelteStatic/A11y.lean,
 * `svelte-model a11y`, the function that the theorems of
 * SvelteStatic/Pkg92AnnexCDiagnostics02.lean and Pkg92AnnexCDiagnostics02Effective.lean are about):
 *
 * - tokens-*: separators, letter case and repeated tokens (a11y.role.tokens);
 * - roles-*: every ARIA role and near misses of each (a11y.no-abstract-role, a11y.unknown-role);
 * - redundant-*: every element and `input` type with its implicit role and with the implicit roles
 *   of the others (a11y.redundant-role);
 * - closest-*: a leaf in every kind of ancestor (a11y.redundant-role.nested, a11y.autofocus,
 *   a11y.figcaption-parent);
 * - required-*: the roles with required properties, with and without each of them, and the semantic
 *   role elements (a11y.required-props);
 * - focus-*: the handlers, the roles, the elements and the conditions of
 *   a11y.interactive-supports-focus;
 * - conflict-*: every element with a role of the other class, the exceptions, and a spread
 *   (a11y.interactive-to-noninteractive, a11y.noninteractive-to-interactive);
 * - effective-*: lists of fallback roles for each element check that reads the effective role
 *   (a11y.role.effective).
 *
 * The abstract syntax is the one that the model constructs from its own parse of the source text;
 * the answers of the oracle `JsText` are computed by tools/lean-check/a11y.js. A test compares the
 * multiset of the codes of the component, which does not say which element is reported. So the
 * elements that the model reports and those that it does not are in different tests, `*-reported`
 * and `*-accepted`. The tables are read from formal/lean/SvelteStatic/A11yTables.lean; only which
 * inputs exist depends on them.
 *
 *   node tools/lean-packages/92-annex-c-diagnostics-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { a11yInputs, a11yExtras, runA11y } from '../lean-check/a11y.js';
import { BIN } from '../lean-syntax/front.js';

const KEY = '92-annex-c-diagnostics-02';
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
/** @param {string} name @param {number} n */
const list = (name, n) => {
	const l = strings(def(name));
	if (l.length !== n) throw new Error(`${name} has ${l.length} entries, not ${n}`);
	return l;
};
const ABSTRACT = list('abstractRoles', 12);
const INTERACTIVE = list('interactiveRoles', 38);
const NONINTERACTIVE = list('nonInteractiveRoles', 88);
const ROLES = [...ABSTRACT, ...INTERACTIVE, ...NONINTERACTIVE, 'generic'];
const HANDLERS = list('interactiveHandlers', 33);
/** A table of names with lists of names. @param {string} name @returns {Array<[string, string[]]>} */
const lists = (name) => [...def(name).matchAll(/\("([a-z]+)",\s*\[([^\]]*)\]\)/g)].map((m) => [m[1], strings(m[2])]);
const REQUIRED = lists('requiredProperties');
if (REQUIRED.length !== 12) throw new Error(`${REQUIRED.length} roles with required properties`);
const EXCEPTIONS = lists('interactiveRoleExceptions');
if (EXCEPTIONS.length !== 7) throw new Error(`${EXCEPTIONS.length} exceptions`);
/** @param {string} name @returns {Map<string, string>} */
const pairs = (name) => new Map([...def(name).matchAll(/\("([a-z0-9]+)", "([a-z]+)"\)/g)].map((m) => [m[1], m[2]]));
const ELEMENT_ROLE = pairs('elementRoles');
const INPUT_ROLE = pairs('inputTypeRoles');
if (ELEMENT_ROLE.size < 40 || INPUT_ROLE.size < 13) throw new Error('implicit roles');
/** The rows of sec-a11y-semantic-role-elements. */
const SEMANTIC = [...def('semanticRoleRows').matchAll(/\("([a-z0-9]+)", (?:none|some \("([a-z]+)", "([a-z]+)"\)), \[([^\]]*)\]\)/g)].map((m) => ({ tag: m[1], cond: m[2] && `${m[2]}="${m[3]}"`, roles: strings(m[4]) }));
if (SEMANTIC.length < 30) throw new Error(`${SEMANTIC.length} semantic role rows`);
/** Elements of HTML (and obsolete ones) that a table could name by mistake: whether a tag name is in
 * a table is checked for these too, not only for the names that the tables of the model have. */
const OTHER_TAGS = ['bdi', 'bdo', 'big', 'blink', 'center', 'cite', 'data', 'font', 'hgroup', 'i', 'kbd', 'keygen', 'map', 'noscript', 'picture', 'q', 'rp', 'rt', 's', 'samp', 'search', 'slot-x', 'small', 'template', 'u', 'var', 'wbr', 'path', 'tspan', 'mi'];
/** The tag names of the tables of sec-a11y-interactivity and sec-a11y-implicit-roles, and others. */
const TAGS = [...new Set([...OTHER_TAGS, ...strings(def('interactiveElements')), ...strings(def('nonInteractiveElements')), ...ELEMENT_ROLE.keys(), 'div', 'span', 'section', 'header', 'b', 'iframe', 'object', 'svg', 'g', 'my-element', 'svelte:element'])].sort();

// ---- the cases --------------------------------------------------------------------------------
/** @typedef {{ name: string, legacy: boolean, source: string, lines: string[], spec: string[], description: string, count?: number }} Case */
/** @type {Case[]} */
const cases = [];
const VOID = new Set(['area', 'br', 'embed', 'hr', 'img', 'input', 'keygen', 'link', 'wbr']);
/** Tag names whose content may not contain text (node_invalid_placement). */
const EMPTY = new Set(['html', 'table', 'tbody', 'tfoot', 'thead', 'tr', 'datalist']);
/** @param {string} tag @param {string} attrs */
const el = (tag, attrs) => {
	const a = attrs && ` ${attrs}`;
	if (tag === 'svelte:element') return `<svelte:element this={tag}${a}>x</svelte:element>`;
	if (VOID.has(tag)) return `<${tag}${a}>`;
	return `<${tag}${a}>${EMPTY.has(tag) ? '' : 'x'}</${tag}>`;
};
/** A legacy component has no `$props`, so that `slot` and `on:` are not reported as deprecated.
 * @param {string[]} lines @param {boolean} legacy */
const source = (lines, legacy) =>
	(legacy ? '<script>\n\tlet x, tag, Child;\n\tfunction f() {}\n</script>\n\n' : '<script>\n\tlet { x, tag, rest, Child } = $props();\n\tfunction f() {}\n</script>\n\n') + lines.join('\n') + '\n';
/** A case, whose elements are split by the answer of the model for the requirements of `spec`.
 * @param {string} name @param {string[]} spec @param {string} description @param {string[]} lines @param {boolean} [legacy] @param {number} [count] */
const add = (name, spec, description, lines, legacy = false, count) => cases.push({ name, spec, description, lines, legacy, source: source(lines, legacy), count });

// a11y.role.tokens
add(
	'tokens-values',
	['a11y.role.tokens', 'a11y.redundant-role'],
	'separators and letter case in the value of role',
	['button', 'BUTTON', 'bUTTOn', ' button', 'button ', 'link  button', 'link&#9;button', 'link&#10;button', 'link&#12;button', 'link&#13;button', 'link \t\n button', 'button button', 'button BUTTON  button', 'button&#xA0;', 'link&#xA0;button', 'link&#x2003;button', 'link&#xB;button', 'link&#x2028;button', 'link&#xFEFF;button', 'link,button', 'button-', 'b&#x1D41;tton', ''].map((v) => el('button', `role="${v}"`)).concat([el('a', 'href="/" role="lin&#x212A;"'), el('a', 'href="/" role="LINK"'), el('a', 'href="/" role="l&#x130;nk"'), el('button', 'ROLE="link button"'), el('button', 'role'), el('button', 'role={x}'), el('button', 'role="button {x}"'), el('button', 'role="button" ROLE="link button"'), el('button', 'Role="none" ROLE="button"')])
);
/** For each per-token rule, an element and a token for which it holds. @type {Array<[string, string, string, string]>} */
const TWICE = [
	['a11y.no-abstract-role', 'div', 'widget', ''],
	['a11y.unknown-role', 'div', 'bogus', ''],
	['a11y.redundant-role', 'button', 'button', ''],
	['a11y.redundant-role.nested', 'header', 'banner', ''],
	['a11y.required-props', 'div', 'heading', ''],
	['a11y.interactive-supports-focus', 'div', 'link', 'onkeyup={f}'],
	['a11y.interactive-to-noninteractive', 'button', 'article', ''],
	['a11y.noninteractive-to-interactive', 'p', 'link', '']
];
add('tokens-each', ['a11y.role.tokens', ...TWICE.map((x) => x[0])], 'each rule is checked for every token, not only for the effective one or for the first', TWICE.map(([, tag, t, a]) => el(tag, `role="${tag === 'p' ? 'none' : 'link'} ${t} ${t.toUpperCase()} generic ${t}" ${a}`.trim())));

// a11y.no-abstract-role, a11y.unknown-role
const svelteRole = (/** @type {string} */ r) => `<svelte:element this={tag} role="${r}" />`;
add('roles-all', ['a11y.no-abstract-role', 'a11y.unknown-role'], 'the 139 ARIA roles', ROLES.map(svelteRole));
add('roles-near-misses', ['a11y.unknown-role'], 'the ARIA roles without their last letter and with one more, and names of Object.prototype', [...ROLES.map((r) => svelteRole(`${r.slice(0, -1)} ${r}x`)), ...['constructor', 'toString', '__proto__', 'doc', 'aria-label', '', ' '].map(svelteRole)], false);

// a11y.redundant-role
const IMPLICIT = [...new Set([...ELEMENT_ROLE.values(), ...INPUT_ROLE.values(), 'combobox', 'menuitem', 'menuitemcheckbox', 'menuitemradio'])].sort();
/** @type {Array<[string, string, string | undefined]>} */
const HOSTS = [
	...TAGS.filter((t) => t !== 'input' && t !== 'menuitem').map((t) => /** @type {[string, string, string | undefined]} */ ([t, '', ELEMENT_ROLE.get(t)])),
	['a', 'href="/"', 'link'],
	['area', 'href={x}', 'link'],
	['a', 'HREF="/"', 'link'],
	...['', 'type', 'type={x}', 'type=""', 'type="TEXT"', 'type="hidden"', 'TYPE="text"'].map((a) => /** @type {[string, string, string | undefined]} */ (['input', a, 'textbox'])),
	...[...INPUT_ROLE].flatMap(([type, role]) => /** @type {Array<[string, string, string | undefined]>} */ ([['input', `type="${type}"`, role], ['input', `type="${type}" list="l"`, role], ['input', `type="${type}" list`, 'combobox']])),
	...['', 'type="command"', 'type="checkbox"', 'type="radio"', 'type="text"'].map((a, i) => /** @type {[string, string, string | undefined]} */ (['menuitem', a, ['menuitem', 'menuitem', 'menuitemcheckbox', 'menuitemradio', 'menuitem'][i]]))
];
add('redundant-own', ['a11y.redundant-role'], 'elements with their implicit role', HOSTS.filter((h) => h[2]).map(([t, a, r]) => el(t, `${a} role="${r}"`.trim())));
add('redundant-conflicting', ['a11y.redundant-role'], 'elements with an implicit role, with the implicit roles of all the others (a spread leaves out the warnings of other rules)', HOSTS.filter((h) => h[2]).map(([t, a, r]) => el(t, `${a} role="${IMPLICIT.filter((x) => x !== r).join(' ')}" {...rest}`.trim())));
add('redundant-other', ['a11y.redundant-role'], 'elements without an implicit role, with the implicit roles of all the others (a spread leaves out the warnings of other rules)', TAGS.filter((t) => !ELEMENT_ROLE.has(t) && t !== 'input' && t !== 'menuitem').map((t) => el(t, `role="${IMPLICIT.join(' ')}" {...rest}`)));

// a11y.redundant-role.nested, a11y.autofocus, a11y.figcaption-parent
/** Around a leaf `@`: every kind of ancestor. @param {string} t the tag name that the rule looks for */
const contexts = (t) => [
	'@',
	`<${t}>@</${t}>`,
	`<${t}><div>@</div></${t}>`,
	`<div><${t}>@</${t}></div>`,
	`<div><my-element>@</my-element></div>`,
	`<${t}><${t}>@</${t}></${t}>`,
	'<svelte:element this={tag}>@</svelte:element>',
	`<${t}><svelte:element this={tag}><div>@</div></svelte:element></${t}>`,
	'<div><svelte:element this={"div"}>@</svelte:element></div>',
	`<${t}>{#if x}@{/if}</${t}>`,
	`<${t}>{#if x}a{:else if tag}a{:else}@{/if}</${t}>`,
	`<${t}>{#each x as y}@{:else}a{/each}</${t}>`,
	`<${t}>{#each x as y}a{:else}@{/each}</${t}>`,
	`<${t}>{#if x}a{:else if tag}@{/if}</${t}>`,
	`<${t}>{#await x}@{:then}a{/await}</${t}>`,
	`<${t}>{#await x}a{:then}@{/await}</${t}>`,
	`<${t}>{#await x then}@{:catch}a{/await}</${t}>`,
	`<${t}>{#await x}a{:catch}@{/await}</${t}>`,
	`<${t}>{#key x}@{/key}</${t}>`,
	`<div>{#key x}{#if x}@{/if}{/key}</div>`,
	`<${t}><Child>@</Child></${t}>`,
	`<${t}><Child>{#snippet s()}@{/snippet}</Child></${t}>`,
	`<${t}>{#snippet s()}@{/snippet}</${t}>`,
	`<${t}>{#if x}{#each x as y}<Child>{#key y}@{/key}</Child>{/each}{/if}</${t}>`,
	'<div><Child>@</Child></div>',
	`<${t}><svelte:boundary>@</svelte:boundary></${t}>`,
	`<${t}><template shadowrootmode="open"><slot>@</slot></template></${t}>`,
	`<template shadowrootmode="open"><slot><${t}>@</${t}></slot></template>`,
	`<svelte:head>@</svelte:head>`
];
/** @param {string} t */
const slots = (t) => [`<${t}><slot>@</slot></${t}>`, `<div><slot>@</slot></div>`, `<${t}><div><slot>@</slot></div></${t}>`, `<${t}><svelte:component this={Child}>@</svelte:component></${t}>`, '<slot>@</slot>', `<Child><svelte:fragment slot="a">@</svelte:fragment></Child>`, `<${t}><slot shadowrootmode="open"><slot>@</slot></slot></${t}>`, `<${t}><slot><slot name="b">@</slot></slot></${t}>`, `<${t}><template shadowrootmode="open"><slot><slot>@</slot></slot></template></${t}>`, `<${t}><svelte:element this={tag} shadowrootmode="open"><slot>@</slot></svelte:element></${t}>`];
/** @type {Array<[string, string, string, string[]]>} */
const LEAVES = [
	['header', 'a11y.redundant-role.nested', '<header role="banner">x</header>', ['section', 'article']],
	['footer', 'a11y.redundant-role.nested', '<footer role="contentinfo">x</footer>', ['article', 'section']],
	['autofocus', 'a11y.autofocus', '<input AutoFocus={x}>', ['dialog']],
	['figcaption', 'a11y.figcaption-parent', '<figcaption>x</figcaption>', ['figure']]
];
for (const [name, req, leaf, [t, other]] of LEAVES) {
	const put = (/** @type {string} */ c) => c.replace('@', () => leaf);
	const others = ['section', 'article', 'dialog', 'figure', 'header', 'main', 'template'].filter((o) => o !== t).map((o) => `<${o}>@</${o}>`);
	add(`closest-${name}`, [req], `${name === 'autofocus' ? 'autofocus' : `a ${name} element`} in every kind of ancestor, with ${t}${other ? ` and ${other}` : ''}`, [...contexts(t), ...others].map(put));
	add(`closest-${name}-legacy`, [req], `${name === 'autofocus' ? 'autofocus' : `a ${name} element`} in slot elements and the legacy special elements, with ${t}`, slots(t).map(put), true);
}
add('closest-other-roles', ['a11y.redundant-role.nested'], 'elements with the nested implicit role of another tag name', [el('header', 'role="contentinfo"'), el('footer', 'role="banner"'), el('div', 'role="banner contentinfo"'), el('svelte:element', 'role="banner"'), el('main', 'role="banner"')]);
add('closest-autofocus-hosts', ['a11y.autofocus'], 'autofocus on the elements themselves', [...['dialog', 'div', 'button', 'svelte:element', 'my-element'].flatMap((t) => ['autofocus', 'autofocus={x}', 'autofocus="false"', 'AUTOFOCUS'].map((a) => el(t, a))), el('Child', 'autofocus'), el('input', 'auto-focus'), el('input', 'autofocus {...rest}'), '<dialog><dialog autofocus>x</dialog></dialog>', '<div><dialog autofocus>x</dialog></div>']);

// a11y.required-props
/** @param {string[]} ps */
const props = (ps) => ps.map((p) => `${p}={x}`).join(' ');
add(
	'required-props',
	['a11y.required-props'],
	'the roles with required properties, with none, some and all of them',
	[
		...REQUIRED.flatMap(([role, ps]) => [el('div', `role="${role}"`), el('div', `role="${role}" ${props(ps)}`), ...(ps.length > 1 ? ps.map((p) => el('div', `role="${role}" ${p}="a"`)) : []), el('div', `role="${role}" {...rest}`)]),
		el('div', `role="${ROLES.filter((r) => !REQUIRED.some(([x]) => x === r)).join(' ')}"`),
		el('div', 'role="switch" ARIA-CHECKED={x}'),
		el('div', 'role="switch" aria-checked'),
		el('div', 'role="switch checkbox" aria-checked={x}'),
		el('div', 'role="switch heading" aria-checked={x}'),
		el('svelte:element', 'role="heading"'),
		el('my-element', 'role="heading"')
	]
);
const NEEDY = REQUIRED.map(([r]) => r).filter((r) => SEMANTIC.some((x) => x.roles.includes(r))).join(' ');
add(
	'required-semantic',
	['a11y.required-props'],
	'the semantic role elements with their roles, and elements whose attribute does not match',
	[
		...SEMANTIC.filter((r) => r.roles.some((x) => REQUIRED.some(([y]) => x === y))).map(({ tag, cond, roles }) => el(tag, `${cond ?? ''} role="${roles.join(' ')}"`.trim())),
		...['type="CHECKBOX" role="checkbox"', 'type={x} role="checkbox"', 'type role="checkbox"', 'TYPE="checkbox" role="checkbox"', 'type="radio" role="checkbox"', 'type="checkbox" role="radio"', 'type="text" role="combobox"', 'role="slider"'].map((a) => el('input', a)),
		el('meter', 'role="meter"'),
		el('svelte:element', 'type="checkbox" role="checkbox"')
	]
);
add('required-all-elements', ['a11y.required-props'], 'the elements of the table of semantic role elements, with all of its roles that have required properties', [...new Set([...SEMANTIC.map((x) => x.tag), ...TAGS])].map((t) => el(t, `role="${NEEDY}"`)));

// a11y.interactive-supports-focus
const FOCUS = ['a11y.interactive-supports-focus'];
add('focus-handlers', FOCUS, 'every interactive handler, and handlers that are not', [...HANDLERS, 'auxclick', 'beforeinput', 'compositionend', 'copy', 'focusin', 'load', 'lostpointercapture', 'paste', 'pointerrawupdate', 'select', 'submit', 'toggle', 'mousewheel', 'focus', 'blur', 'input', 'change', 'wheel', 'scroll', 'gotpointercapture', 'touch', 'Click', 'clickcapture', 'doubleclick'].map((h) => el('div', `role="button" on${h}={f}`)).concat(['onclick="{f}"', 'onfocus={f} onclick={f}', '{...rest} onclick={f}', '{@attach f} onclick={f}', '{@attach f}'].map((a) => el('div', `role="button" ${a}`))));
add('focus-directives', FOCUS, 'on: directives as handlers', ['on:click={f}', 'on:click', 'on:click|once={f}', 'on:focus={f}', 'on:Click={f}', 'on:focus={f} on:keyup={f}'].map((h) => el('div', `role="button" ${h}`)), true);
add('focus-roles', FOCUS, 'every ARIA role on a static element with a handler', ROLES.map((r) => `<span role="${r}" onkeyup={f}></span>`));
add('focus-elements', FOCUS, 'an interactive role and a handler on every element', [...TAGS.map((t) => el(t, 'role="tab" ondrop={f}')), el('a', 'href="/" role="tab" ondrop={f}'), el('area', 'href={x} role="tab" ondrop={f}'), el('section', 'aria-label="l" role="tab" ondrop={f}'), el('section', 'aria-labelledby={x} role="tab" ondrop={f}')]);
add(
	'focus-conditions',
	FOCUS,
	'the attributes that suppress the warning, and near misses',
	['', '{...rest}', 'disabled', 'disabled=""', 'disabled="false"', 'disabled={x}', 'disabled="{x}"', 'DISABLED', 'aria-disabled="true"', 'aria-disabled="TRUE"', 'aria-disabled', 'aria-disabled={x}', 'aria-disabled="false"', 'aria-hidden="true"', 'aria-hidden', 'aria-hidden={x}', 'aria-hidden="false"', 'aria-hidden=""', 'ARIA-HIDDEN="true"', 'tabindex="0"', 'tabindex={x}', 'tabindex', 'tabindex="-1"', 'TABINDEX="0"', 'contenteditable', 'hidden'].flatMap((a) => ['div', 'svelte:element'].map((t) => el(t, `role="button" onclick={f} ${a}`.trim())))
);

// a11y.interactive-to-noninteractive, a11y.noninteractive-to-interactive
const variants = [...TAGS.map((t) => [t, '']), ['a', 'href="/"'], ['area', 'href={x}'], ['section', 'aria-label="l"'], ['section', 'aria-labelledby']];
add('conflict-interactive', ['a11y.interactive-to-noninteractive'], 'a non-interactive role on every element', variants.map(([t, a]) => el(t, `${a} role="note"`.trim())));
add('conflict-interactive-roles', ['a11y.interactive-to-noninteractive'], 'every ARIA role on an interactive element', ROLES.map((r) => `<canvas role="${r}"></canvas>`));
add('conflict-noninteractive', ['a11y.noninteractive-to-interactive'], 'an interactive role on every element', variants.map(([t, a]) => el(t, `${a} role="tabpanel"`.trim())));
add('conflict-noninteractive-roles', ['a11y.noninteractive-to-interactive'], 'every ARIA role on a non-interactive element', ROLES.map((r) => `<p role="${r}"></p>`));
add(
	'conflict-exceptions',
	['a11y.noninteractive-to-interactive'],
	'the interactive roles that the exceptions allow, and the others',
	EXCEPTIONS.flatMap(([t, rs]) => [el(t, `role="${rs.join(' ')}"`), el(t, `role="${INTERACTIVE.filter((r) => !rs.includes(r)).join(' ')}"`)])
);
add(
	'conflict-spread',
	['a11y.interactive-to-noninteractive', 'a11y.noninteractive-to-interactive'],
	'only a spread suppresses the warnings',
	['input', 'button', 'td'].flatMap((t) => [el(t, 'role="note"'), el(t, 'role="note" {...rest}'), el(t, '{...x} role="note"'), el(t, '{@attach f} role="note"')]).concat(['li', 'h1', 'form'].flatMap((t) => [el(t, 'role="link"'), el(t, 'role="link" {...rest}'), el(t, '{...x} role="link"'), el(t, '{@attach f} role="link"')]))
);

// a11y.role.effective
const FALLBACKS = ['switch checkbox', 'button link', 'none button', 'button none', 'bogus none', 'widget none', 'bogus widget', 'widget bogus', 'widget', ' widget', 'WIDGET', 'NONE', 'none', 'NOTE', 'bogus', 'Bogus link', 'generic button', 'note button', 'button note', 'presentation note', 'generic', 'window', 'widget note none', '', ' ', ' note', 'link&#xA0;note', 'note&#xA0;link'];
/** @type {Array<[string, string, string, string]>} */
const EFFECTIVE = [
	['click', 'a11y.click-events', 'div', 'onclick={f}'],
	['tabindex', 'a11y.noninteractive-tabindex', 'li', 'tabindex="0"'],
	['noninteractive', 'a11y.noninteractive-interactions', 'li', 'onmousedown={f}'],
	['static', 'a11y.static-interactions', 'div', 'onkeyup={f}'],
	['props', 'a11y.supports-props.explicit', 'li', 'aria-checked="true"']
];
for (const [name, req, tag, a] of EFFECTIVE) add(`effective-${name}`, ['a11y.role.effective', req], `lists of fallback roles on ${tag} with ${a}`, [...FALLBACKS.map((r) => el(tag, `role="${r}" ${a}`)), ...['role', 'role={x}', 'role="link {x}"', 'ROLE="link"', ''].map((r) => el(tag, `${r} ${a}`.trim()))]);

// ---- the model --------------------------------------------------------------------------------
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
const elements = [...new Set(cases.flatMap((c) => c.lines.map((l) => source([l], c.legacy))))];
const alone = new Map((await answers(elements)).map((r, i) => [elements[i], r]));
for (const c of cases.splice(0)) {
	const n = (/** @type {string} */ l) => countOf(alone.get(source([l], c.legacy)), c.spec);
	const reported = c.lines.filter((l) => n(l) > 0);
	const accepted = c.lines.filter((l) => n(l) === 0);
	const total = reported.reduce((k, l) => k + n(l), 0);
	if (!reported.length || !accepted.length) add(c.name, c.spec, c.description, c.lines, c.legacy, total);
	else {
		add(`${c.name}-accepted`, c.spec, `${c.description}: the elements that are not reported`, accepted, c.legacy, 0);
		add(`${c.name}-reported`, c.spec, `${c.description}: the elements that are reported`, reported, c.legacy, total);
	}
}
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two tests have the same name');
const outs = await answers(cases.map((c) => c.source));

/** The requirements of the package that are rules: each must be cited by a test with its warning. */
const REQS = ['a11y.no-abstract-role', 'a11y.unknown-role', 'a11y.redundant-role', 'a11y.redundant-role.nested', 'a11y.required-props', 'a11y.interactive-supports-focus', 'a11y.interactive-to-noninteractive', 'a11y.noninteractive-to-interactive', 'a11y.autofocus', 'a11y.figcaption-parent'];
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Set<string>} */
const emitted = new Set();
let warnTests = 0;
cases.forEach((c, i) => {
	const r = outs[i];
	if (r.mode !== (c.legacy ? 'legacy' : 'runes')) throw new Error(`${c.name}: mode ${r.mode}`);
	if (countOf(r, c.spec) !== c.count) throw new Error(`${c.name}: ${countOf(r, c.spec)} warnings of ${c.spec}, not ${c.count}`);
	/** @type {string[]} */
	const codes = r.warnings.map((/** @type {any} */ w) => w.code).sort();
	/** @type {string[]} */
	const rules = r.warnings.map((/** @type {any} */ w) => w.rule);
	rules.forEach((x) => emitted.add(x));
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
