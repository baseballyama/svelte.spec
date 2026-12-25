#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-92-annex-c-diagnostics-03) for the
 * accessibility rules that are made once per element and look at names, handlers and static values
 * (sec-a11y-attribute-model, sec-a11y-interaction-checks, sec-a11y-element-specific-checks) from the
 * Lean model (formal/lean/SvelteStatic/A11y.lean, `svelte-model a11y`, the function that the
 * theorems of SvelteStatic/Pkg92AnnexCDiagnostics03*.lean are about):
 *
 * - exact-*: names of attributes that differ from a name of the clause in letter case or by a letter
 *   (a11y.attr.exact-name);
 * - handler-*: the forms that contribute a handler name, and handler names that no rule looks for
 *   (a11y.attr.handlers);
 * - click-*, tabindex-*, noninteractive-*, static-*: the elements, the roles, the handlers and the
 *   conditions of the four interaction rules;
 * - mouse-*: both mouse handlers with every combination of the focus handlers
 *   (a11y.mouse-events.mouseover, a11y.mouse-events.mouseout);
 * - link-*, missing-*, alt-*, distracting-*: the element-specific rules;
 * - unlisted-*: elements named like properties of `Object.prototype` (a11y.prototype-names). They
 *   have a spread, since without one the reference fails with an internal TypeError (Annex F,
 *   sec-annex-f-a11y-prototype; test 92-diagnostics/prototype-names).
 *
 * The abstract syntax is the one that the model constructs from its own parse of the source text;
 * the answers of the oracle `JsText` are computed by tools/lean-check/a11y.js. A test compares the
 * multiset of the codes of the component, which does not say which element is reported. So the
 * elements that the model reports and those that it does not are in different tests, `*-reported`
 * and `*-accepted`. The tables are read from formal/lean/SvelteStatic/A11yTables.lean; only which
 * inputs exist depends on them.
 *
 *   node tools/lean-packages/92-annex-c-diagnostics-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { a11yInputs, a11yExtras, runA11y } from '../lean-check/a11y.js';
import { BIN } from '../lean-syntax/front.js';

const KEY = '92-annex-c-diagnostics-03';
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
const ROLES = [...list('abstractRoles', 12), ...list('interactiveRoles', 38), ...list('nonInteractiveRoles', 88), 'generic'];
const HANDLERS = list('interactiveHandlers', 33);
/** Handler names that no table has, some of which a rule names. */
const OTHER_HANDLERS = ['auxclick', 'beforeinput', 'copy', 'load', 'gotpointercapture', 'paste', 'select', 'submit', 'toggle', 'focus', 'blur', 'focusin', 'focusout', 'input', 'change', 'wheel', 'scroll', 'touch', 'doubleclick'];
/** Elements that a table could name by mistake: whether a tag name is in a table is checked for
 * these too, not only for the names that the tables of the model have. */
const OTHER_TAGS = ['bdi', 'bdo', 'big', 'blink', 'center', 'cite', 'data', 'font', 'hgroup', 'i', 'kbd', 'keygen', 'map', 'noscript', 'picture', 'q', 'rp', 'rt', 's', 'samp', 'search', 'small', 'template', 'u', 'var', 'wbr', 'path', 'tspan', 'mi', 'div', 'span', 'section', 'header', 'b', 'iframe', 'object', 'svg', 'g', 'my-element', 'svelte:element'];
const TAGS = [...new Set([...OTHER_TAGS, ...strings(def('interactiveElements')), ...strings(def('nonInteractiveElements')), ...[...def('elementRoles').matchAll(/\("([a-z0-9]+)",/g)].map((m) => m[1])])].sort();
if (TAGS.length < 90) throw new Error(`${TAGS.length} tag names`);

// ---- the cases --------------------------------------------------------------------------------
/** @typedef {{ name: string, legacy: boolean, source: string, lines: string[], spec: string[], rules: string[], description: string, count?: number }} Case */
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
/** A legacy component has no `$props`, so that `on:` is not reported as deprecated.
 * @param {string[]} lines @param {boolean} legacy */
const source = (lines, legacy) =>
	(legacy ? '<script>\n\tlet x, tag;\n\tfunction f() {}\n</script>\n\n' : '<script>\n\tlet { x, tag, rest, onclick } = $props();\n\tfunction f() {}\n</script>\n\n') + lines.join('\n') + '\n';
/** A case, whose elements are split by the answer of the model for the rules `rules`.
 * @param {string} name @param {string[]} spec @param {string} description @param {string[]} lines @param {{ legacy?: boolean, rules?: string[], count?: number }} [o] */
const add = (name, spec, description, lines, { legacy = false, rules = spec, count } = {}) => cases.push({ name, spec, rules, description, lines: [...new Set(lines)], legacy, source: source([...new Set(lines)], legacy), count });

// a11y.attr.exact-name
const MISSING = 'a11y.missing-attribute.required';
/** For a rule, elements whose answer depends on whether an attribute has the exact name.
 * @type {Array<[string, string, string, string, string]>} tag, other attributes, name, value, rule */
const NAMED = [
	['img', '', 'alt', '="photo"', MISSING],
	['iframe', '', 'title', '={x}', MISSING],
	['object', '', 'aria-label', '="l"', MISSING],
	['area', '', 'aria-labelledby', '={x}', MISSING],
	['html', '', 'lang', '="en"', MISSING],
	['a', '', 'href', '="/"', 'a11y.missing-attribute.href'],
	['a', '', 'xlink:href', '="/"', 'a11y.missing-attribute.href'],
	['a', '', 'id', '="i"', 'a11y.missing-attribute.href'],
	['a', '', 'name', '="i"', 'a11y.missing-attribute.href'],
	['a', 'href="/"', 'href', '="#"', 'a11y.invalid-attribute'],
	['input', '', 'type', '="image"', 'a11y.missing-attribute.input-image'],
	['input', 'type="image"', 'alt', '=""', 'a11y.missing-attribute.input-image'],
	['img', 'alt="a photo"', 'aria-hidden', '="true"', 'a11y.img-redundant-alt'],
	['div', 'onclick={f}', 'aria-hidden', '="true"', 'a11y.click-events'],
	['div', 'onclick={f}', 'role', '="none"', 'a11y.click-events'],
	['p', '', 'tabindex', '="0"', 'a11y.noninteractive-tabindex'],
	['p', 'onclick={f}', 'contenteditable', '', 'a11y.noninteractive-interactions'],
	['section', 'onclick={f}', 'aria-label', '="l"', 'a11y.noninteractive-interactions'],
	['div', 'role="switch"', 'aria-checked', '={x}', 'a11y.required-props'],
	['div', 'role="link" onkeyup={f}', 'tabindex', '="0"', 'a11y.interactive-supports-focus'],
	['li', '', 'aria-required', '="true"', 'a11y.supports-props.implicit'],
	['li', 'role="listitem"', 'aria-required', '="true"', 'a11y.supports-props.explicit'],
	['label', '', 'for', '="i"', 'a11y.label-control'],
	['video', '', 'src', '="v"', 'a11y.media-caption'],
	['video', 'src="v"', 'muted', '', 'a11y.media-caption'],
	['button', 'aria-hidden="false"', 'inert', '', 'a11y.consider-explicit-label'],
	['input', 'type="text"', 'autocomplete', '="bad"', 'a11y.autocomplete'],
	['input', 'autocomplete="bad"', 'type', '={x}', 'a11y.autocomplete'],
	['a', '', 'aria-disabled', '="true"', 'a11y.missing-attribute.href'],
	['button', '', 'title', '="t"', 'a11y.consider-explicit-label'],
	['button', '', 'aria-label', '={x}', 'a11y.consider-explicit-label'],
	['button', '', 'aria-labelledby', '="i"', 'a11y.consider-explicit-label'],
	['input', 'role="checkbox"', 'type', '="checkbox"', 'a11y.redundant-role'],
	['input', 'type="text" role="combobox"', 'list', '="l"', 'a11y.redundant-role'],
	['div', 'role="button" onclick={f}', 'disabled', '', 'a11y.interactive-supports-focus'],
	['div', 'role="button" onclick={f}', 'aria-disabled', '="true"', 'a11y.interactive-supports-focus'],
	['div', 'aria-activedescendant="i"', 'tabindex', '="0"', 'a11y.aria-activedescendant'],
	['div', 'role="heading"', 'aria-level', '="2"', 'a11y.required-props'],
	['div', 'role="option"', 'aria-selected', '={x}', 'a11y.required-props'],
	['div', 'role="slider"', 'aria-valuenow', '={x}', 'a11y.required-props'],
	['div', 'role="combobox" aria-controls="i"', 'aria-expanded', '={x}', 'a11y.required-props'],
	['div', 'role="combobox" aria-expanded={x}', 'aria-controls', '="i"', 'a11y.required-props']
];
/** Another prefix than `xlink:` is reported with attribute_illegal_colon. @param {string} n */
const nearly = (n) => n.includes(':') ? ['xlink:HREF', 'xlink:hrefs'] : [n.toUpperCase(), n[0].toUpperCase() + n.slice(1), n.slice(0, -1) + n.slice(-1).toUpperCase(), `${n}-`, `data-${n}`];
add(
	'exact-names',
	['a11y.attr.exact-name'],
	'attributes whose names are those that the rules look up, exactly, in another letter case and with more letters',
	NAMED.flatMap(([tag, o, n, v]) => {
		const t = (/** @type {string} */ m) => {
			const s = el(tag, `${o} ${m}${v}`.trim());
			// an element without content (a11y.consider-explicit-label)
			return tag === 'button' ? s.replace('>x<', '><') : s;
		};
		return (o.startsWith('href') ? [] : [t(n)]).concat(nearly(n).filter((m) => !(m.startsWith('data') && n.startsWith('aria'))).map(t));
	}),
	{ rules: [...new Set(NAMED.map((x) => x[4]))] }
);
add(
	'exact-children',
	['a11y.attr.exact-name', 'a11y.consider-explicit-label', 'a11y.media-caption'],
	'names of attributes of the elements inside',
	[
		...['alt', 'ALT', 'alt-'].map((n) => `<button><img ${n}="p"></button>`),
		...['popover', 'POPOVER', 'data-popover'].map((n) => `<a href="/"><b ${n}>x</b></a>`),
		...['kind', 'KIND', 'Kind'].map((n) => `<video src="v"><track ${n}="captions"></video>`)
	],
	{ rules: ['a11y.consider-explicit-label', 'a11y.media-caption', MISSING] }
);

// a11y.attr.handlers
/** @param {string} h */
const cap = (h) => h[0].toUpperCase() + h.slice(1);
const INTERACTION = ['a11y.click-events', 'a11y.static-interactions', 'a11y.noninteractive-interactions', 'a11y.mouse-events.mouseover', 'a11y.mouse-events.mouseout'];
add(
	'handler-unread',
	['a11y.attr.handlers'],
	'event attributes whose handler names no rule looks for: another letter case, a capture handler, and near misses',
	HANDLERS.flatMap((h) => [`<p on${cap(h)}={f}>x</p>`, `<div on${h}capture={f}>x</div>`]).concat(['on={f}', 'ONCLICK={f}', 'On={f}', 'Onclick={f}', 'onclick-={f}'].map((a) => `<div ${a}>x</div>`), [`<div ${HANDLERS.map((h) => `on${h.toUpperCase()}={f}`).join(' ')}>x</div>`]),
	{ rules: INTERACTION }
);
add(
	'handler-shielding',
	['a11y.attr.handlers', 'a11y.click-events', 'a11y.mouse-events.mouseover', 'a11y.mouse-events.mouseout'],
	'handlers whose names are not those that would suppress a warning, and those that are',
	['onKeydown', 'onkeyupcapture', 'onKEYPRESS', 'onkeydown', 'onkeyup', 'onkeypress'].map((h) => `<div onclick={f} ${h}={f}>x</div>`).concat(
		['onFocus', 'onfocuscapture', 'onfocusincapture', 'onfocus', 'onfocusin'].map((h) => `<b onmouseover={f} ${h}={f}>x</b>`),
		['onBlur', 'onblurcapture', 'onFocusout', 'onblur', 'onfocusout'].map((h) => `<b onmouseout={f} ${h}={f}>x</b>`)
	)
);
add(
	'handler-forms',
	['a11y.attr.handlers', ...INTERACTION],
	'the notations of a handler: a quoted expression, a shorthand, several handlers, and other items that are none',
	['onclick="{f}"', "onclick='{f}'", 'onclick={() => {}}', 'onclick={undefined}', '{onclick}', 'onfocus={f} onclick={f}', 'onclick={f} onscroll={f}', '{@attach f}', 'class:click={x}', 'style:click={x}', 'data-onclick={f}', 'click={f}', 'use:f'].map((a) => `<div ${a}>x</div>`)
);
add(
	'handler-directives',
	['a11y.attr.handlers', ...INTERACTION],
	'on: directives with and without a handler and modifiers, and with another letter case',
	['on:click', 'on:click={f}', 'on:click|once', 'on:click|preventDefault|capture={f}', 'on:click="{f}"', 'on:Click={f}', 'on:clickcapture={f}', 'on:click on:keydown', 'on:click on:keydown|once={f}', 'on:click on:Keydown', 'on:mouseover', 'on:mouseover on:focus', 'on:mouseout={f} on:blur|once', 'on:mouseout on:mouseover', 'on:click-={f}', 'on:custom'].flatMap((h) => [`<div ${h}>x</div>`, `<li ${h}>x</li>`]),
	{ legacy: true }
);

// the interaction rules
/** Conditions that suppress an interaction rule, and near misses. */
const CONDITIONS = ['', '{...rest}', 'aria-hidden="true"', 'aria-hidden', 'aria-hidden={x}', 'aria-hidden="{x}"', 'aria-hidden="false"', 'aria-hidden=""', 'hidden', 'disabled', 'aria-disabled="true"', 'contenteditable', 'contenteditable="false"', 'contenteditable={x}', 'role', 'role={x}', 'role=""', 'role="{x}"', 'role="link {x}"', 'role="Bogus"', 'role="none"', 'role="bogus none"', 'role="link"', 'role="article"', 'role="generic"', 'role="window"', 'tabindex="0"', '{@attach f}'];
/** Attributes on which the interactivity of an element depends. @type {Array<[string, string]>} */
const VARIANTS = [...TAGS.map((t) => /** @type {[string, string]} */ ([t, ''])), ['a', 'href="/"'], ['a', 'href={x}'], ['a', 'href'], ['a', 'HREF="/"'], ['a', 'xlink:href="/"'], ['area', 'href={x}'], ['section', 'aria-label="l"'], ['section', 'aria-labelledby={x}'], ['section', 'title="l"']];
/** @type {Array<[string, string, string, string, string[]]>} name, requirement, attributes, tag of the role and handler tests, tags of the condition tests */
const RULES = [
	['click', 'a11y.click-events', 'onclick={f}', 'span', ['div', 'p', 'button', 'svelte:element']],
	['tabindex', 'a11y.noninteractive-tabindex', 'tabindex="0"', 'span', ['div', 'li', 'button', 'svelte:element']],
	['noninteractive', 'a11y.noninteractive-interactions', 'onmousedown={f}', 'span', ['div', 'li', 'button', 'svelte:element']],
	['static', 'a11y.static-interactions', 'ondrop={f}', 'b', ['div', 'li', 'button', 'svelte:element']]
];
for (const [name, req, a, tag, hosts] of RULES) {
	add(`${name}-elements`, [req], `${a} on every element`, VARIANTS.map(([t, o]) => el(t, `${o} ${a}`.trim())));
	add(`${name}-roles`, [req], `every ARIA role on ${tag} and button with ${a}`, ROLES.flatMap((r) => [`<${tag} role="${r}" ${a}></${tag}>`]).concat(['none', 'article', 'link', 'window', 'generic'].map((r) => `<button role="${r}" ${a}>x</button>`)));
	add(`${name}-conditions`, [req], `the attributes that suppress the warning for ${a}, and near misses`, CONDITIONS.filter((c) => !(name === 'tabindex' && c.startsWith('tabindex'))).flatMap((c) => hosts.map((t) => el(t, `${a} ${c}`.trim()))));
}
add('click-keys', ['a11y.click-events'], 'onclick with every other handler', [...HANDLERS.filter((h) => h !== 'click'), ...OTHER_HANDLERS].map((h) => `<div onclick={f} on${h}={f}>x</div>`));
add('tabindex-values', ['a11y.noninteractive-tabindex'], 'the values of tabindex', ['tabindex', 'tabindex=""', 'tabindex={x}', 'tabindex="{x}"', 'tabindex="-{x}"', 'tabindex={-1}', ...['0', '1', '-1', '-0', '-0.5', '0.5', ' 2 ', '0x10', '1e-9', 'abc', '1px', 'Infinity', '-Infinity', ' ', '-', '-1e-999', '&#48;', '&#45;1', 'null', 'true'].map((v) => `tabindex="${v}"`), 'TABINDEX="0"'].map((a) => el('div', a)));
add('noninteractive-handlers', ['a11y.noninteractive-interactions'], 'every handler on a non-interactive element', [...HANDLERS, ...OTHER_HANDLERS].map((h) => `<li on${h}={f}>x</li>`));
add('static-handlers', ['a11y.static-interactions'], 'every handler on a static element', [...HANDLERS, ...OTHER_HANDLERS].map((h) => `<b on${h}={f}>x</b>`));

// a11y.mouse-events.mouseover, a11y.mouse-events.mouseout
const MOUSE = ['a11y.mouse-events.mouseover', 'a11y.mouse-events.mouseout'];
/** The subsets of a list. @param {string[]} l @returns {string[][]} */
const subsets = (l) => (l.length ? subsets(l.slice(1)).flatMap((s) => [s, [l[0], ...s]]) : [[]]);
const mouse = [['mouseover'], ['mouseout'], ['mouseover', 'mouseout']].map((m) => [m, subsets(['focus', 'focusin', 'blur', 'focusout'])]);
/** @param {string[]} m @param {string[][]} s */
const mouseLines = (m, s) => s.map((k) => `<b ${[...m, ...k].map((h) => `on${h}={f}`).join(' ')}>x</b>`);
add('mouse-one', MOUSE, 'one mouse handler with every combination of the focus handlers', mouse.slice(0, 2).flatMap(([m, s]) => mouseLines(/** @type {string[]} */ (m), /** @type {string[][]} */ (s))));
const both = mouseLines(/** @type {string[]} */ (mouse[2][0]), /** @type {string[][]} */ (mouse[2][1]));
add('mouse-both-twice', MOUSE, 'both mouse handlers without a focus handler: two warnings for each element', [both[0], ...['p', 'button', 'svelte:element', 'my-element', 'canvas'].map((t) => el(t, 'onmouseout={f} onmouseover={f}'))]);
add('mouse-both', MOUSE, 'both mouse handlers with every combination of the focus handlers', both.slice(1));
add('mouse-spread', MOUSE, 'only a spread suppresses the warnings', ['onmouseover={f}', 'onmouseout={f}', 'onmouseover={f} onmouseout={f}'].flatMap((a) => ['{...rest}', '{@attach f}', 'aria-hidden="true"', 'role="none"', 'role={x}', 'contenteditable', 'tabindex="-1"', 'disabled'].map((o) => `<b ${a} ${o}>x</b>`).concat([`<b {...rest} ${a}>x</b>`, `<svelte:element this={tag} ${a} />`, `<svelte:element this={tag} ${a} {...rest} />`])));
add('mouse-others', MOUSE, 'other mouse and pointer handlers', [...HANDLERS, ...OTHER_HANDLERS].filter((h) => !['mouseover', 'mouseout'].includes(h)).map((h) => `<b on${h}={f}>x</b>`));

// a11y.invalid-attribute
const URLS = ['', '#', ' ', '# ', ' #', '#a', '##', '/', '?', 'javascript:void(0)', 'JavaScript:x', 'javascript:', 'javascript', 'javascript :x', ' javascript:x', '&#9;javascript:x', '&#1;javascript:', '- !javascript:x', 'xjavascript:x', '_javascript:x', '0javascript:x', 'java&#115;cript:x', '&#x17F;javascript:x', 'java&#x17F;cript:x', '&#xE9;javascript:x', '/javascript:x', 'http://javascript:x', '&#35;', 'j&#10;avascript:x', 'mailto:a', 'data:x', '&#x1F600;javascript:'];
add('link-values', ['a11y.invalid-attribute'], 'the values of href', URLS.map((v) => el('a', `href="${v}"`)));
add(
	'link-attributes',
	['a11y.invalid-attribute'],
	'href and xlink:href with each other, and their other forms',
	['href', 'href={x}', 'href="{x}"', 'href="#{x}"', "href={'#'}", 'href=#', "href='#'", 'xlink:href="#"', 'xlink:href=""', 'xlink:href="javascript:"', 'xlink:href="/"', 'xlink:href', 'xlink:href={x}', 'href="/" xlink:href="#"', 'xlink:href="#" href="/"', 'href="#" xlink:href="/"', 'xlink:href="/" href=""', 'href={x} xlink:href="#"', 'href xlink:href="#"', 'HREF="#" xlink:href="/"', 'HREF="#"', 'xlink:HREF="#"', 'xlink:hrefs="#"', 'href="#" {...rest}', 'href="#" id="i"', 'href="#" aria-disabled="true"', 'href="#" role="button"', 'href="#" onclick={f}', '{...rest}', 'title="#"', 'id="#"'].map((a) => el('a', a))
);
add('link-elements', ['a11y.invalid-attribute'], 'href="#" on every element', [...TAGS, 'use', 'image'].map((t) => el(t, 'href="#"')).concat(['use', 'image', 'link'].map((t) => el(t, 'xlink:href="#"'))));

// a11y.missing-attribute.*
const HREF = ['a11y.missing-attribute.href'];
/** The forms of an attribute. @param {string} n */
const forms = (n) => ['', n, `${n}=""`, `${n}={x}`, `${n}="{x}"`, `${n}="i"`, `${n}="{x}i"`, `${n}=" "`, `${n}={''}`];
add('missing-href-names', HREF, 'the forms of id and name on an element a', forms('id').flatMap((i) => forms('name').map((n) => el('a', `${i} ${n}`.trim()))));
add('missing-href-others', HREF, 'aria-disabled, a spread, and other attributes on an element a', ['aria-disabled="true"', 'aria-disabled', 'aria-disabled={x}', 'aria-disabled="false"', 'aria-disabled="TRUE"', 'aria-disabled="true" id=""', 'aria-disabled=""', 'ARIA-DISABLED="true"', 'href', 'href=""', 'href={x}', 'xlink:href', 'xlink:href=""', 'xlink:href={x}', '{...rest}', 'id="" {...rest}', '{@attach f}', 'title="t"', 'class="c"', 'onclick={f}', 'role="link"', 'aria-hidden="true"', 'rel="r"', 'target="t"', 'disabled'].map((a) => el('a', a)));
add(
	'missing-input-image',
	['a11y.missing-attribute.input-image'],
	'the forms of type, and the attributes that name an image input',
	['type="image"', "type='image'", 'type=image', 'type="im&#97;ge"', 'type="IMAGE"', 'type="image "', 'type={x}', "type={'image'}", 'type="{x}"', 'type', 'type=""', 'TYPE="image"', 'type="submit"', ''].map((a) => el('input', a)).concat(
		['alt', 'aria-label', 'aria-labelledby'].flatMap((n) => [n, `${n}=""`, `${n}={x}`, `${n}="a"`, n.toUpperCase()].map((a) => el('input', `type="image" ${a}`))),
		['title="t"', 'id="i"', 'name="n"', 'src="s"', 'value="v"', 'aria-hidden="true"', '{...rest}', '{@attach f}', 'aria-describedby="i"'].map((a) => el('input', `type="image" ${a}`)),
		['button', 'svelte:element', 'my-element'].map((t) => el(t, 'type="image"'))
	)
);
/** The attributes of the table of required attributes, and others. */
const NAMES = ['alt', 'aria-label', 'aria-labelledby', 'lang', 'title', 'href', 'src', 'name', 'id', 'aria-describedby', 'summary', 'data'];
const REQ_TAGS = ['area', 'html', 'iframe', 'img', 'object', 'input', 'embed', 'video', 'svg', 'canvas', 'div', 'svelte:element'];
add('missing-required-elements', [MISSING], 'every element without attributes', TAGS.map((t) => el(t, '')));
add('missing-required-names', [MISSING], 'one attribute on the elements with required attributes and others', REQ_TAGS.flatMap((t) => NAMES.map((n) => el(t, `${n}={x}`))));
add('missing-required-forms', [MISSING], 'the forms of a required attribute, and a spread', [['area', 'alt'], ['html', 'lang'], ['iframe', 'title'], ['img', 'alt'], ['object', 'aria-label']].flatMap(([t, n]) => [n, `${n}=""`, `${n}="a"`, `${n}="{x}"`, `${n}=" "`, '{...rest}', `{@attach f}`, 'aria-hidden="true"', 'role="none"', 'hidden'].map((a) => el(t, a))));

// a11y.img-redundant-alt. A static aria-hidden other than "true" is in 90-formal-static-a11y/img-alt-001,
// an expected failure (Annex F, sec-annex-f-img-alt-aria-hidden-false).
const ALTS = ['image', 'picture', 'photo', 'Photo of a cat', 'an IMAGE', 'my picture.', 'images', 'photos', 'photograph', 'imagery', 'pictured', 'a_photo', 'photo_1', 'photo1', '1photo', 'photo-1', '(photo)', 'pho to', 'photo&#xE9;', '&#xE9;photo', 'image,photo', 'a cat', '', ' ', 'im&#97;ge', 'photo&#x1F600;', 'pic', 'img', 'phot&#x3BF;', 'photoimage', 'telephoto photo', '&#10;photo&#10;'];
add('alt-values', ['a11y.img-redundant-alt'], 'the values of alt', ALTS.map((v) => el('img', `alt="${v}"`)));
add(
	'alt-conditions',
	['a11y.img-redundant-alt'],
	'the forms of alt and aria-hidden, a spread, and other elements',
	['alt', 'alt={x}', 'alt="photo {x}"', "alt={'photo'}", "alt='photo'", 'alt=photo', 'ALT="photo"', 'title="photo" alt=""', 'aria-label="photo" alt="a"'].map((a) => el('img', a)).concat(
		['aria-hidden="true"', 'aria-hidden', 'aria-hidden={x}', 'aria-hidden=""', 'ARIA-HIDDEN="true"', '{...rest}', '{@attach f}', 'role="none"', 'hidden', 'src="photo"'].map((a) => el('img', `alt="photo" ${a}`)),
		['area', 'input', 'svelte:element', 'image'].map((t) => el(t, 'alt="photo"')),
		[el('input', 'type="image" alt="photo"')]
	)
);

// a11y.distracting
add('distracting-elements', ['a11y.distracting'], 'every element', [...TAGS, 'Blink', 'MARQUEE', 'blinks', 'x-marquee'].filter((t) => !/^[A-Z]/.test(t)).map((t) => el(t, '{...rest}')));
add('distracting-attributes', ['a11y.distracting'], 'distracting elements with attributes', ['blink', 'marquee'].flatMap((t) => ['', '{...rest}', 'aria-hidden="true"', 'role="none"', 'hidden', 'tabindex="-1"', 'title="t"', 'onfocus={f}'].map((a) => el(t, a))));

// a11y.prototype-names
const PROTOTYPE = ['constructor', 'toString', 'valueOf', 'hasOwnProperty', 'isPrototypeOf', 'propertyIsEnumerable', 'toLocaleString'];
const UNLISTED = ['a11y.prototype-names'];
add(
	'unlisted-accepted',
	UNLISTED,
	'elements named like properties of Object.prototype, with a spread and attributes that need an entry in a table to be reported',
	PROTOTYPE.flatMap((t) => ['{...rest}', 'role="button link heading listitem banner" {...rest}', 'role="row" onclick={f} onmouseover={f} {...rest}', 'aria-label="l" aria-required="true" {...rest}', 'href="#" alt="photo" type="image" {...rest}', 'aria-hidden="true" {...rest}'].map((a) => `<${t} ${a}></${t}>`)),
	{ rules: [] }
);
add(
	'unlisted-reported',
	[...UNLISTED, 'a11y.noninteractive-tabindex', 'a11y.no-abstract-role'],
	'elements named like properties of Object.prototype are treated like any other element without an entry',
	[...PROTOTYPE, 'my-element', 'div'].flatMap((t) => [`<${t} tabindex="0" {...rest}></${t}>`, `<${t} role="widget" tabindex="-1" {...rest}></${t}>`]),
	{ rules: ['a11y.noninteractive-tabindex', 'a11y.no-abstract-role'] }
);
add(
	'unlisted-around',
	[...UNLISTED, 'a11y.label-control', 'a11y.figcaption-parent', 'a11y.redundant-role.nested', 'a11y.autofocus'],
	'elements named like properties of Object.prototype around and inside others (the block is there because the reference parser fails on an element directly inside one)',
	PROTOTYPE.flatMap((t) => [`<label><${t} {...rest}></${t}></label>`, `<figure><${t} {...rest}>{#if x}<figcaption>x</figcaption>{/if}</${t}></figure>`, `<section><${t} {...rest}>{#if x}<header role="banner">x</header>{/if}</${t}></section>`, `<dialog><${t} {...rest}>{#if x}<input autofocus>{/if}</${t}></dialog>`]),
	{ rules: ['a11y.label-control', 'a11y.figcaption-parent', 'a11y.redundant-role.nested', 'a11y.autofocus'] }
);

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
/** The number of warnings of some rules. @param {any} r @param {string[]} rules */
const countOf = (r, rules) => r.warnings.filter((/** @type {any} */ w) => rules.includes(w.rule)).length;

// split the cases by the answer for each element alone
const elements = [...new Set(cases.flatMap((c) => c.lines.map((l) => source([l], c.legacy))))];
const alone = new Map((await answers(elements)).map((r, i) => [elements[i], r]));
for (const c of cases.splice(0)) {
	const n = (/** @type {string} */ l) => countOf(alone.get(source([l], c.legacy)), c.rules);
	const reported = c.lines.filter((l) => n(l) > 0);
	const accepted = c.lines.filter((l) => n(l) === 0);
	const total = reported.reduce((k, l) => k + n(l), 0);
	if (!reported.length || !accepted.length) add(c.name, c.spec, c.description, c.lines, { ...c, count: total });
	else {
		add(`${c.name}-accepted`, c.spec, `${c.description}: the elements that are not reported`, accepted, { ...c, count: 0 });
		add(`${c.name}-reported`, c.spec, `${c.description}: the elements that are reported`, reported, { ...c, count: total });
	}
}
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two tests have the same name');
const outs = await answers(cases.map((c) => c.source));

/** The requirements of the package that are rules: each must be cited by a test with its warning. */
const REQS = ['a11y.click-events', 'a11y.noninteractive-tabindex', 'a11y.noninteractive-interactions', 'a11y.static-interactions', 'a11y.mouse-events.mouseover', 'a11y.mouse-events.mouseout', 'a11y.invalid-attribute', 'a11y.missing-attribute.href', 'a11y.missing-attribute.input-image', 'a11y.missing-attribute.required', 'a11y.img-redundant-alt', 'a11y.distracting'];
/** @type {Map<string, string>} */
const files = new Map();
/** @type {Set<string>} */
const emitted = new Set();
let warnTests = 0;
cases.forEach((c, i) => {
	const r = outs[i];
	if (r.mode !== (c.legacy ? 'legacy' : 'runes')) throw new Error(`${c.name}: mode ${r.mode}`);
	if (countOf(r, c.rules) !== c.count) throw new Error(`${c.name}: ${countOf(r, c.rules)} warnings of ${c.rules}, not ${c.count}`);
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
