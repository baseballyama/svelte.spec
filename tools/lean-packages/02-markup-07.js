#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-02-markup-07) for the errors and warnings of single
 * elements and attributes (sec-element-classification, sec-self-closing-tags, sec-raw-text-elements,
 * sec-attributes-early-errors, sec-attributes-warnings), the work package 02-markup-07, from the Lean
 * model of the static semantics (formal/lean/SvelteStatic/Pkg02Markup07*.lean, Annex D):
 * `svelte-model check-attrs` gives the diagnostics of `checkMarkup`, the function that the theorems of the
 * package are about, with the codes of the package and those about slot elements, and says which elements
 * named `slot` are regular elements.
 *
 * The input is that of `check-codes`: the abstract syntax of the Lean front end and the answers of the
 * JavaScript oracles.
 *
 * A test expects the error of the component, or the multiset of all its warnings; the runtime test expects
 * a DOM `slot` element for the `slot` elements that the model says are regular, and the content of the
 * others in their place. The runtime test of attr.warning.quoted takes the DOM of a component with quoted
 * single expressions from `svelte-model render`, whose lowering is that of `quoted_same`.
 *
 * The script also compares, for the cases and for TABLE (every kind of element with every kind of
 * attribute, in runes mode and in legacy mode; element names with and without prefixes, self-closing and
 * not, inside and outside a shadow root and `svelte:head`; every name of the lists of void, SVG and MathML
 * element names of the reference and of the model; pairs of items of a start tag; places where an import can
 * be referenced) and OPTIONS (what can keep a diagnostic away: `svelte-ignore` comments, `warningFilter`, a
 * custom renderer), the model with
 * `compile` of the reference, and stops if they differ in the codes or in where a diagnostic is. The
 * reference throws the first error, which must be one of those of the model. A source text with an error of
 * another rule says nothing and is left out.
 *
 *   node tools/lean-packages/02-markup-07.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { compile } from 'svelte/compiler';
import { convert } from '../lean-check/convert.js';
import { codesInput, warningCodes } from '../lean-check/codes.js';
import { declarations } from '../lean-check/unified.js';
import { rekey, run } from '../lean-check/unified-run.js';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-02-markup-07';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const FILENAME = 'main.svelte';
const check = process.argv.includes('--check');

const SPECIAL = 'markup.classify.special';
const SHADOW = 'markup.classify.slot-shadowroot';
const LOWERCASE = 'markup.warning.component-name-lowercase';
const SELF = 'markup.warning.self-closing';
const TEXTAREA = 'markup.textarea.value-conflict';
const NAME = 'attr.name.invalid';
const UNQUOTED = 'attr.unquoted-sequence';
const SEQUENCE = 'attr.sequence-expression';
const COLON = 'attr.warning.illegal-colon';
const PROPERTY = 'attr.warning.property-name';
const IS = 'attr.warning.avoid-is';
const QUOTED = 'attr.warning.quoted';
const DUPLICATE = 'attr.duplicate';

const E = {
	name: 'attribute_invalid_name', unquoted: 'attribute_unquoted_sequence', sequence: 'attribute_invalid_sequence_expression',
	duplicate: 'attribute_duplicate', tag: 'svelte_meta_invalid_tag', textarea: 'textarea_invalid_content',
	slotName: 'slot_element_invalid_name', slotDefault: 'slot_element_invalid_name_default', slotItem: 'slot_element_invalid_attribute'
};
const W = {
	colon: 'attribute_illegal_colon', property: 'attribute_invalid_property_name', is: 'attribute_avoid_is', quoted: 'attribute_quoted',
	self: 'element_invalid_self_closing_tag', lowercase: 'component_name_lowercase', slot: 'slot_element_deprecated'
};
const ERRORS = Object.values(E);
const CODES = [...ERRORS, ...Object.values(W)];

// ---- the cases ------------------------------------------------------------------------------------
/** @typedef {{ name: string, spec: string[], what: string, expect: string | string[], source: string, options: any }} Case */
/** @type {Case[]} */
const CASES = [];
/**
 * A component with what is expected: the code of an error, or the codes of all warnings.
 * @param {string} name @param {string[]} spec @param {string} what @param {string | string[]} expect @param {string} source @param {any} [options] compile options
 */
const add = (name, spec, what, expect, source, options = {}) => CASES.push({ name, spec, what, expect, source: `${source}\n`, options });
const times = (/** @type {number} */ n, /** @type {string} */ code) => Array(n).fill(code);
const RUNES = "<script>\n\timport C from './C.svelte';\n\tlet { s = 1 } = $props();\n</script>\n\n";
const LEGACY = "<script>\n\timport C from './C.svelte';\n\texport let s = 1;\n</script>\n\n";

// attr.name.invalid
const CHARS = { caret: '^', dollar: '$', at: '@', percent: '%', ampersand: '&', hash: '#', question: '?', exclamation: '!', bar: '|', 'left-paren': '(', 'right-paren': ')', 'left-bracket': '[', 'right-bracket': ']', 'left-brace': '{', 'right-brace': '}', asterisk: '*', plus: '+', tilde: '~', semicolon: ';' };
for (const [n, c] of Object.entries(CHARS)) add(`name-${n}`, [NAME], `An attribute name that contains ${c}`, E.name, `<p a${c}b="1"></p>`);
add('name-digit', [NAME], 'An attribute name that starts with a digit', E.name, '<p b={1} 0a></p>');
add('name-hyphen', [NAME], 'An attribute name of a svelte:element that starts with a hyphen', E.name, `<svelte:element this={'p'} -a="1"></svelte:element>`);
add('name-dot', [NAME], 'An attribute name that starts with a dot, in a nested element', E.name, '{#if true}<p><b .a></b></p>{/if}');
add('name-accepted', [NAME], 'Digits, hyphens and dots after the first character, other characters, and names of component attributes, are accepted', [], `${RUNES}<p a0-.b="1" a,b="2" é="3" a\`b="4" _="5"></p>\n<C 1a="1" a@b="2" />`);

// attr.unquoted-sequence, attr.sequence-expression
const HOSTS = [['regular', '<p A></p>'], ['svelte-element', "<svelte:element this={'p'} A></svelte:element>"], ['component', '<C A />']];
for (const [n, h] of HOSTS) add(`unquoted-${n}`, [UNQUOTED], `An unquoted value of two chunks (${n})`, E.unquoted, RUNES + h.replace('A', n === 'regular' ? 'a=b{s}' : 'a={s}{s}'));
add('unquoted-accepted', [UNQUOTED], 'An unquoted value of one chunk, and a quoted value of several chunks', [], `${RUNES}<p a=b c={s} d="b{s}" e='{s}{s}'></p>\n<C a=b c={s} d="b{s}" />`);
add('unquoted-legacy', [UNQUOTED, SEQUENCE, QUOTED], 'In legacy mode, unquoted sequences, sequence expressions and quoted expressions are accepted', [], `${LEGACY}<p a=b{s} c={s}{s} d={s, s} e="{s, s}"></p>\n<C a=b{s} d={s, s} e="{s}" />\n<x-a e="{s}"></x-a>\n<svelte:element this={'p'} a=b{s} d={s, s}></svelte:element>`);
for (const [n, h] of HOSTS.slice(0, 2)) {
	add(`sequence-${n}`, [SEQUENCE], `A sequence expression as an expression value (${n})`, E.sequence, RUNES + h.replace('A', 'a={s, s}'));
	add(`sequence-quoted-${n}`, [SEQUENCE], `A sequence expression as the only chunk of a quoted value (${n})`, E.sequence, RUNES + h.replace('A', 'a="{s, s}"'));
}
add('sequence-accepted', [SEQUENCE], 'A parenthesized sequence expression, and one in a value of several chunks', [], `${RUNES}<p a={(s, s)} b="{(s, s)}" c="x{s, s}" d="{s, s}{s}"></p>\n<svelte:element this={'p'} a={(s, s)} c="x{s, s}"></svelte:element>`);

// attr.duplicate
add('duplicate-attribute', [DUPLICATE], 'Two attributes with the same name, with others and a spread attribute between them', E.duplicate, '<p a="1" b {...{}} a={2}></p>');
add('duplicate-shorthand', [DUPLICATE], 'An attribute and a shorthand attribute with the same name, of a component', E.duplicate, `${RUNES}<C s="1" {s} />`);
add('duplicate-bind', [DUPLICATE], 'An attribute and a bind: directive with the same name', E.duplicate, '<script>\n\tlet value = $state();\n</script>\n\n<input value="1" bind:value />');
add('duplicate-bind-bind', [DUPLICATE], 'Two bind: directives with the same name', E.duplicate, '<script>\n\tlet value = $state();\n</script>\n\n<input bind:value bind:value />');
add('duplicate-class', [DUPLICATE], 'Two class: directives with the same name', E.duplicate, '<p class:a={true} b class:a={false}></p>');
add('duplicate-style', [DUPLICATE], 'Two style: directives with the same name', E.duplicate, '<p style:color="red" style:color="blue"></p>');
add('duplicate-options', [DUPLICATE], 'Two attributes with the same name of svelte:options', E.duplicate, '<svelte:options namespace="svg" namespace="html" />');
add('duplicate-accepted', [DUPLICATE], 'Names that differ in case, class: and style: directives with the name of an attribute or of each other, other directives, spread attributes and attributes of other elements are no duplicates', [], `<script>\n\tconst f = () => {};\n\tconst o = {};\n</script>\n\n<p a="1" A="2" color="3" class:a={true} class:A={true} class:color={true} style:color="red" use:f use:f {...o} {...o}><b a="1"></b></p>`);
add('duplicate-this', [DUPLICATE], 'Attributes, class: directives and style: directives named this are no duplicates', [], '<p this="1" this="2" class:this={true} class:this={false} style:this="a" style:this="b"></p>');

// attr.warning.*
const COLONS = 'a:b="1" xlink:href="2" xml:lang="3" xmlns:c="4" xmlx:d="5" XML:e="6"';
add('colon', [COLON], 'Names with a colon, with and without one of the three prefixes, of a regular element and a svelte:element', times(6, W.colon), `<p ${COLONS}></p>\n<svelte:element this={'p'} ${COLONS}></svelte:element>`);
add('colon-components', [COLON], 'Names with a colon of a component, svelte:component and svelte:self', times(3, W.colon), `${LEGACY}<C a:b="1" xlink:href="2" />\n<svelte:component this={C} a:b="1" xml:lang="2" />\n{#if s}<svelte:self a:b="1" xmlns:c="2" />{/if}`);
add('property', [PROPERTY], 'className and htmlFor on a regular element and a svelte:element; not on a component, and not with other names', times(4, W.property), `${RUNES}<p className="a" htmlFor="b"></p>\n<svelte:element this={'p'} className="a" htmlFor={s}></svelte:element>\n<C className="a" htmlFor="b" />\n<p class="a" classname="b" htmlfor="c"></p>`);
add('is', [IS], 'An attribute named is on a regular element and a svelte:element; not on a component, and not with another case', times(2, W.is), `${RUNES}<p is="x-a"></p>\n<svelte:element this={'p'} is={s}></svelte:element>\n<C is="x-a" />\n<p IS="x-a"></p>`);
add('quoted-component', [QUOTED], 'A quoted single expression on a component', [W.quoted, W.quoted], `${RUNES}<C a="{s}" b='{s}' c={s} d="{s}{s}" e="x{s}" f="x" />`);
add('quoted-custom-element', [QUOTED], 'A quoted single expression on an element whose name contains a hyphen', [W.quoted], `${RUNES}<x-a a="{s}" c={s} e="x{s}"></x-a>`);
add('quoted-is', [QUOTED, IS], 'A quoted single expression on an element with an is attribute', [W.is, W.quoted], `${RUNES}<p is="x-a" a="{s}"></p>`);
add('quoted-other', [QUOTED], 'A quoted single expression on another regular element, a svelte:element, and as the this attribute of svelte:component', ['svelte_component_deprecated'], `${RUNES}<p a="{s}"></p>\n<svelte:element this={'x-a'} a="{s}"></svelte:element>\n<svelte:component this="{C}" />`);
add('quoted-special', [QUOTED], 'A quoted single expression on svelte:component and svelte:self', [W.quoted, W.quoted, 'svelte_component_deprecated', 'svelte_self_deprecated'], `${RUNES}<svelte:component this={C} a="{s}" />\n{#if s}<svelte:self s="{s - 1}" />{/if}`);

const IGNORED = `${RUNES.replace('let {', "import { widget } from './widget.js';\n\tlet {")}<!-- svelte-ignore attribute_avoid_is, attribute_invalid_property_name, element_invalid_self_closing_tag, attribute_illegal_colon, component_name_lowercase -->
<div><p is="x-a" className="a" a:b="c" /><widget></widget><C a="{s}" /></div>
<p is="x-a" className="a" a:b="{s}" />`;

// markup.warning.self-closing
add('self-closing', [SELF], 'Self-closing elements whose names are neither void, SVG nor MathML names', times(5, W.self), '<div />\n<x-a />\n<textarea />\n<bR />\n{#if true}<b><span /></b>{/if}');
add('self-closing-prefix', [SELF], 'Self-closing elements with a prefix: only the name after it counts', times(2, W.self), '<svg:rect />\n<div:br />\n<m:mi />\n<a:div />\n<br:div />');
add('self-closing-accepted', [SELF], 'Self-closing void, SVG and MathML elements, and elements that are not self-closing or not regular', [], `${LEGACY}<br /><input /><svg /><math><mi /></math><svg><rect /></svg>\n<div>{s}</div><C /><svelte:element this={'p'} />\n<slot />`);

// markup.textarea.value-conflict
add('textarea-text', [TEXTAREA], 'A textarea with content and a value attribute', E.textarea, '<textarea value="a">b</textarea>');
add('textarea-space', [TEXTAREA], 'White space is content of a textarea', E.textarea, '<textarea value> </textarea>');
add('textarea-expression', [TEXTAREA], 'A textarea with an expression tag as content, and a value attribute after a spread attribute', E.textarea, '<textarea {...{}} value={1}>{2}</textarea>');
add('textarea-accepted', [TEXTAREA], 'A textarea with a value attribute without content, or with content and an attribute with another name', [], '<textarea value="a"></textarea>\n<textarea VALUE="a">b</textarea>\n<textarea name="value">b</textarea>\n<div value="a">b</div>');

// markup.warning.component-name-lowercase
const IMPORT = (/** @type {string} */ body, /** @type {string} */ rest = '') => `<script>\n\timport { widget } from './widget.js';${rest}\n</script>\n\n${body}`;
add('lowercase', [LOWERCASE], 'The name of an import that is never referenced', times(2, W.lowercase), IMPORT('<widget></widget>\n{#if true}<div><widget></widget></div>{/if}'));
add('lowercase-module', [LOWERCASE], 'The name of an import of the module script, a default import and a renamed import', times(3, W.lowercase), `<script module>\n\timport widget from './widget.js';\n\timport { x as gadget } from './widget.js';\n\timport * as all from './widget.js';\n</script>\n\n<widget></widget>\n<gadget></gadget>\n<all></all>`);
add('lowercase-referenced', [LOWERCASE], 'The name of an import that the template references', [], IMPORT('<widget></widget>\n{widget}'));
add('lowercase-other', [LOWERCASE], 'The names of other bindings: a variable, and an each item that shadows an import', [], "<script>\n\timport { item } from './widget.js';\n\tconst gadget = 1;\n</script>\n\n<gadget></gadget>\n{#each [1] as item}<item></item>{/each}");

// a custom renderer, svelte-ignore comments
const HOST = '<p is="x-a" className="a" a:b="c"></p>\n<div />\n<textarea value="a">b</textarea>';
add('custom-renderer', [IS, PROPERTY, SELF, TEXTAREA, COLON], 'With a custom renderer, only attribute_illegal_colon is reported', [W.colon], HOST, { experimental: { customRenderer: 'renderer' } });
add('custom-renderer-off', [IS, PROPERTY, SELF, TEXTAREA, COLON], 'The same component without a custom renderer', E.textarea, HOST);
add('ignored', [IS, PROPERTY, SELF, COLON, QUOTED, LOWERCASE], 'An HTML comment suppresses the warnings that it names, for the element after it and its content, and no others', [W.is, W.property, W.self, W.colon, W.quoted, W.quoted], IGNORED);

// markup.classify.special
for (const [n, t] of [['unknown', 'foo'], ['empty', ''], ['case', 'Head'], ['longer', 'headers'], ['shorter', 'windo']]) add(`special-${n}`, [SPECIAL], `<svelte:${t}> is no special element`, E.tag, n === 'unknown' ? `<div>{#if true}<svelte:${t}>a</svelte:${t}>{/if}</div>` : `<svelte:${t} />`);
add('special-names', [SPECIAL], 'The ten names of special elements', [], `<svelte:options namespace="html" />\n${LEGACY}<svelte:head></svelte:head>\n<svelte:window />\n<svelte:document />\n<svelte:body />\n<svelte:element this={'p'}></svelte:element>\n<svelte:component this={C}><svelte:fragment slot="a"></svelte:fragment></svelte:component>\n<svelte:boundary></svelte:boundary>\n{#if s}<svelte:self />{/if}`);

// markup.classify.slot-shadowroot, and the elements that are not regular
add('slot-shadowroot', [SHADOW, SELF, PROPERTY], 'A slot element in a shadow root is a regular element and not reported as a slot element', [W.self, W.property], `${RUNES}<div shadowrootmode="open"><slot name="{s}" className="a"></slot>{#if s}<b><slot /></b>{/if}</div>`);
add('slot-shadowroot-name', [SHADOW, NAME], 'The rules for attribute names apply to a slot element in a shadow root', E.name, '<div shadowrootmode="open"><slot 1a></slot></div>');
add('slot-legacy', [SHADOW], 'A slot element without a regular element with shadowrootmode around it is a slot element', times(4, W.slot), `${RUNES}<slot name="a" className="a" />\n<div shadowrootmode="open"></div><slot name="b"></slot>\n<C shadowrootmode="open"><slot name="c"></slot></C>\n<slot name="d" shadowrootmode="open"></slot>`);
const RUNTIME = '<div shadowrootmode="open"><slot name="x">a</slot></div><p><slot name="y">b</slot></p>';

// ---- the sources that are only compared ---------------------------------------------------------
/** @type {string[]} */
const TABLE = [];
const ATTRS = ['a', '1a', '.a="b"', '-a={s}', 'a@b', 'a:b', 'xml:a', 'xlink:a="{s}"', 'xmlns:a', 'xmlnsa:b', 'className', 'htmlFor={s}', 'is', 'is="{s}"', 'IS', 'a="{s}"', "a='{s}'", 'a={s}', 'a="{s}b"', 'a=b{s}', 'a={s}{s}', 'a={s, s}', 'a="{s, s}"', 'a={(s, s)}', 'a="b{s, s}"', '{s}', 'a a', 'a A', 'this', 'this="{s}"', 'this={s, s}', 'this={s}{s}', 'this this', 'is a="{s}"', 'class:a class:a', 'class:a a', 'style:a="b" style:a="b"', 'class:a style:a="b"', 'let:a', '{@attach (s, s)}', '{@attach s, s}', 'name="{s}"', 'name="default"'];
const PLACES = ['<p A></p>', '<p A />', '<x-a A></x-a>', "<svelte:element this={'p'} A></svelte:element>", "<svelte:element this=\"{'p'}\" A />", '<C A />', '<svelte:component this={C} A />', '<svelte:component this="{C}" A />', '<svelte:component this={s, C} A />', '<svelte:component this={C}{s} A />', '<svelte:element this={s, s} A />', '<svelte:element this="{s, s}" A />', '<svelte:element this={s}{s} A />', '<svelte:element this=a{s} A />', '{#if s}<svelte:self A />{/if}', '<slot A></slot>', '<slot A />', '<div shadowrootmode="open"><slot A /></div>', '<slot shadowrootmode="open"><slot A /></slot>', '<C shadowrootmode="open"><slot A /></C>', '<svelte:head><title A>x</title></svelte:head>', '<svelte:head><b><title A></title></b></svelte:head>', '<svg><title A>x</title></svg>', '<C><svelte:fragment A></svelte:fragment></C>', '<svelte:window A />', '<svelte:body A />', '<svelte:boundary A>x</svelte:boundary>', '<svelte:options A />', '<textarea A>x</textarea>', '<textarea value A>x</textarea>', '<div><textarea value A> </textarea></div>'];
for (const script of [RUNES, LEGACY]) for (const p of PLACES) for (const a of ATTRS) TABLE.push(script + p.replace('A', () => a));
const PREFIXES = ['', 'a:', 'a-b:', 'a1:', 'svg:', 'A:', 'svelte:', 'Svelte:', 'sveltee:'];
const NAMES = 'div br bR rect clipPath clippath mi math svg input foreignObject slot title textarea x-a h1 head window options element Head annotation-xml wbr a b'.split(' ');
for (const p of PREFIXES) for (const n of NAMES) for (const f of [(/** @type {string} */ t) => `<${t} />`, (/** @type {string} */ t) => `<${t}></${t}>`]) {
	for (const w of ['X', '<div shadowrootmode="open">X</div>', '<svelte:head>X</svelte:head>', '<svelte:head>{#if 1}X{/if}</svelte:head>']) TABLE.push(w.replace('X', () => f(p + n)));
}
const ITEMS = ['a', 'a="b"', '{a}', 'A', 'value', 'bind:value', 'bind:value={a}', 'class:value', 'class:a', 'style:a="b"', 'style:value', 'use:a', 'on:a', '{...a}', 'this', 'this="a"', 'class:this', 'class:this={a}', 'style:this="a"', 'transition:a', '{@attach a}'];
for (const i of ITEMS) for (const j of ITEMS) for (const m of ['', ' b']) TABLE.push(`<script>\n\tlet a, value;\n</script>\n<input ${i}${m} ${j}>`);
for (const n of ['slot', 'title', 'widget']) for (const imp of [`import ${n} from './a.js';`, `import { ${n} } from './a.js';`, `const ${n} = 1;`, `import ${n} from './a.js'; ${n};`]) {
	for (const b of [`<${n}></${n}>`, `<svelte:head><${n}></${n}></svelte:head>`, `<div shadowrootmode="open"><${n}></${n}></div>`, `{#each [1] as ${n}}<${n}></${n}>{/each}`, `{#snippet f(${n})}<${n}></${n}>{/snippet}`, `<${n} a={${n}}></${n}>`, `{#each [1] as i}<${n}></${n}>{i}{/each}`]) {
		for (const m of ['', ' module']) TABLE.push(`<script${m}>\n\t${imp}\n</script>\n${b}`);
	}
}

// every void, SVG and MathML element name of the reference and of the model, self-closing
const LISTS = [
	...fs.readFileSync(path.join(ROOT, 'node_modules/svelte/src/utils.js'), 'utf8').matchAll(/const (?:VOID_ELEMENT_NAMES|SVG_ELEMENTS|MATHML_ELEMENTS) = \[([^\]]*)\]/g),
	...fs.readFileSync(path.join(ROOT, 'formal/lean/SvelteStatic/CodesBase.lean'), 'utf8').matchAll(/def (?:svgElementNames|mathmlElementNames|isVoidName)\b[^[]*\[([^\]]*)\]/g)
];
if (LISTS.length !== 6) throw new Error(`${LISTS.length} lists of element names`);
const LISTED = new Set(LISTS.flatMap((m) => [...m[1].matchAll(/["']([^"']+)["']/g)].map((q) => q[1])));
for (const n of LISTED) for (const p of ['', 'a:', 'a1:']) TABLE.push(`<${p}${n} />`, `<${p}${n.toUpperCase()} />`);
for (const n of 'abbr address article aside audio b body button canvas caption center code data datalist dd del details dfn dialog dl dt em fieldset figure footer form h1 header html i iframe ins kbd label legend li main map mark menu meter nav noscript object ol optgroup option output p picture pre progress q ruby s samp script search section select small span strong style sub summary sup table tbody td template textarea tfoot th thead time title tr u ul var video'.split(' ')) TABLE.push(`<div><${n} /></div>`);
// where a name counts as a reference of an import; the same places with another name do not
for (const imp of ["import widget from './a.js';", "import { other as widget } from './a.js';", "import * as widget from './a.js';"]) {
	for (const n of ['widget', 'widgets']) {
		for (const b of ['{N}', '{N.a}', '{o.widget}', '{{ widget: 1 }.a}', '{{ N }.a}', '{(N) => N}', '{() => N}', '<p title={N}></p>', '<p title="a{N}"></p>', '<p {N}></p>', '<p {...N}></p>', '<p {@attach N}></p>', '<p use:N></p>', '<p transition:N></p>', '<p in:N></p>', '<p class:N></p>', '<p class:widget={1}></p>', '<p style:N></p>', '<p style:widget="1"></p>', '<p onclick={N}></p>', '<p widget="N"></p>', '{#if N}a{/if}', '{#each N as i}{i}{/each}', '{#key N}a{/key}', '{#await N}a{/await}', '{@render N()}', '{@html N}', '{#if 1}{@const a = N}{a}{/if}', '{#snippet a(b = N)}{b}{/snippet}', '<svelte:element this={N}></svelte:element>', '<C a={N} />', '<N.a />', 'N', '<!-- N -->', '<style>N { color: red }</style>']) {
			TABLE.push(`<script>\n\t${imp}\n\tlet o = {}, C, widgets = 1;\n</script>\n<widget></widget>\n${b.replaceAll('N', n)}`);
		}
		for (const j of ['N;', 'const a = N;', 'const a = () => N;', 'function f(N) { return N; }', '{ let N = 1; N; }', 'const a = { N };', 'const a = { N: 1 };', 'export { N };', 'export { N as b };', 'const a = $derived(N);', '$effect(() => { N; });', '$N;', 'const a = typeof N;', '// N', "const a = 'N';"]) {
			TABLE.push(`<script>\n\t${imp}\n\tlet o = {}, C, widgets = 1;\n\t${j.replaceAll('N', n)}\n</script>\n<widget></widget>`);
		}
	}
	TABLE.push(`<script module>\n\t${imp}\n</script>\n<script>\n\twidget;\n</script>\n<widget></widget>`, `<script module>\n\t${imp}\n</script>\n<script>\n\tlet widget;\n</script>\n<widget></widget>`);
}
// what can keep a diagnostic away: comments, the warningFilter option, a custom renderer, the mode
/** @type {Array<[string, any]>} */
const OPTIONS = [];
const WARNED = [...Object.values(W)];
const NOISY = ['<p is="a" className="b" a:b="c"></p>', '<p is="a" a="{s}" />', '<x-a a="{s}" className="b" />', '<div><b htmlFor="c" /></div>', '<svelte:element this={\'p\'} is="a" className="b" a:b="c" />', '<C a="{s}" a:b="c" />', '<widget></widget>', '<slot is="a" className="b" />', '<div shadowrootmode="open"><slot is="a" className="b" /></div>', '<textarea value="a">b</textarea>', '<textarea value="a" />', '<p 1a></p>', '<p a a></p>', '<p a={s, s}></p>', '<p a={s}{s}></p>', '<svelte:foo />'];
const HEAD = (/** @type {string} */ decl, first = '') => `${first}<script>\n\timport C from './C.svelte';\n\timport widget from './widget.js';\n\t${decl}\n</script>\n\n`;
for (const b of NOISY) {
	for (const head of [HEAD('let { s } = $props();'), HEAD('export let s;')]) {
		for (const code of WARNED) {
			OPTIONS.push([`${head}<!-- svelte-ignore ${code} -->\n${b}`, {}], [`${head}<!-- svelte-ignore ${code} -->\n<div>${b}</div>\n${b}`, {}], [head + b, { warningFilter: (/** @type {any} */ w) => w.code !== code }]);
		}
		OPTIONS.push([`${head}<!-- svelte-ignore ${WARNED.join(', ')} -->\n${b}`, {}], [head + b, { warningFilter: () => false }], [head + b, { warningFilter: () => true }]);
		OPTIONS.push([head + b, { experimental: { customRenderer: true } }], [head + b, { experimental: { customRenderer: 'renderer' } }], [`<svelte:options customRenderer={null} />\n${head}${b}`, { experimental: { customRenderer: 'renderer' } }]);
	}
	for (const runes of [true, false]) OPTIONS.push([HEAD('let s = 1;') + b, { runes }], [HEAD('let s = 1;', `<svelte:options runes={${runes}} />\n`) + b, {}]);
}

// ---- the model and the reference -----------------------------------------------------------------
/** @typedef {{ code: string, start: number, stop?: number }} Found */
/** A diagnostic with its place; the reference reports an unknown special element at its name. @param {Found} d */
const placed = (d) => `${d.code}@${d.start}`;
/** @param {any} w @returns {Found} */
const found = (w) => ({ code: w.code, start: w.code === E.tag ? w.position[0] - 1 : w.position?.[0] });
/** The warning codes, for the `warningFilter` option. */
const ALL_WARNINGS = warningCodes(ROOT);
/** The reference. @param {[string, any]} item */
function reference([source, options]) {
	try {
		return { warnings: compile(source, { filename: FILENAME, ...options }).warnings.map(found) };
	} catch (e) {
		return { error: found(e) };
	}
}

/** The output of `check-attrs` for each source text; null when the front end rejects it. @param {Array<[string, any]>} list @returns {Promise<any[]>} */
async function model(list) {
	const convs = list.map(([s, options]) => {
		try {
			return convert(s, options);
		} catch {
			return null;
		}
	});
	const items = list.map(([s], k) => {
		const item = astItem(s, { fragments: convs[k]?.syntax.fragments ?? [] });
		return { ...item, declarations: declarations(s, item) };
	});
	const asts = await runAst(items, { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	/** @type {any[]} */
	const inputs = [];
	const at = asts.map((/** @type {any} */ a, /** @type {number} */ k) => {
		// the parser of the reference rejects the source text (two attributes with one name, an unknown special
		// element): no JavaScript facts, which these two errors do not need
		const conv = convs[k] ?? { syntax: { externals: [], fragments: [] }, static: { bound: [], sites: [] }, options: { runes: list[k][1].runes ?? null, customElement: false, experimentalAsync: false } };
		if (!a.ok) return -1;
		const rk = rekey(a.component, conv.syntax, conv.static);
		return inputs.push(codesInput({ ...conv, component: a.component, syntax: rk.syntax, static: rk.static }, list[k][0], list[k][1], { filename: FILENAME, warnings: ALL_WARNINGS })) - 1;
	});
	const outs = inputs.length ? run('check-attrs', inputs) : [];
	return at.map((/** @type {number} */ i, /** @type {number} */ k) => {
		if (i < 0) return null;
		const o = outs[i];
		if (o.error) throw new Error(`${JSON.stringify(list[k][0])}: ${o.error}`);
		return { found: o.diagnostics.map((/** @type {any} */ d) => ({ code: d.code, start: d.span.start, stop: d.span.stop })), slots: o.slots };
	});
}

/** @type {Array<[string, any]>} */
const sources = [...CASES.map((c) => /** @type {[string, any]} */ ([c.source, c.options])), ...[RUNTIME, ...new Set(TABLE)].map((s) => /** @type {[string, any]} */ ([s, {}])), ...OPTIONS];
const refs = sources.map(reference);
// a source text with an error of another rule says nothing
const kept = sources.map((_, k) => k).filter((k) => k < CASES.length || refs[k].warnings || ERRORS.includes(refs[k].error?.code ?? ''));
/** @type {Map<number, any>} */
const outs = new Map();
for (let a = 0; a < kept.length; a += 5000) {
	const part = kept.slice(a, a + 5000);
	(await model(part.map((k) => sources[k]))).forEach((o, j) => outs.set(part[j], o));
}
let differences = 0;
for (const k of kept) {
	const ref = refs[k];
	const got = /** @type {Found[] | undefined} */ (outs.get(k)?.found);
	const errors = (got ?? []).filter((d) => ERRORS.includes(d.code)).map(placed);
	const mine = !got ? 'rejected' : JSON.stringify(errors.length ? errors : got.map(placed).sort());
	const theirs = JSON.stringify(ref.error ? placed(ref.error) : (ref.warnings ?? []).filter((w) => CODES.includes(w.code)).map(placed).sort());
	// the reference reports a sequence expression at the expression, the model at its attribute; and an error
	// of a slot element at its attribute, the model at the element
	const inside = (/** @type {Found} */ d) => [E.sequence, E.slotName, E.slotDefault, E.slotItem].includes(d.code) && d.code === ref.error?.code && d.start <= ref.error.start && ref.error.start < (d.stop ?? 0);
	if (got && ref.error ? errors.includes(placed(ref.error)) || got.some(inside) : mine === theirs) continue;
	if (++differences <= 20) console.error(`the model and the reference differ:\n${sources[k][0]}\n${JSON.stringify(sources[k][1])}\nmodel:     ${mine}\nreference: ${theirs}\n`);
}
if (differences) {
	console.error(`${differences} of ${kept.length} components differ`);
	process.exit(1);
}

// ---- the tests -----------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
/** @type {string[]} */
const unexpected = [];
/** The code of a test. @param {string[]} spec @param {string} what @param {string} body */
const test = (spec, what, body) => `// Generated by tools/lean-packages/02-markup-07.js from the Lean model of the static semantics
// (formal/lean/SvelteStatic/Pkg02Markup07*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${what} (generated from the Lean model)`)},
${body}
});
`;
CASES.forEach((c, k) => {
	const codes = /** @type {Found[]} */ (outs.get(k).found).map((d) => d.code);
	const error = codes.find((x) => ERRORS.includes(x));
	// the warnings of other rules, which a case names in its expectation
	const other = Array.isArray(c.expect) ? c.expect.filter((w) => !CODES.includes(w)) : [];
	const result = error ?? [...codes, ...other].sort();
	if (JSON.stringify(result) !== JSON.stringify(Array.isArray(c.expect) ? [...c.expect].sort() : c.expect)) unexpected.push(`${c.name}: the model gives ${JSON.stringify(codes)}`);
	const others = (refs[k].warnings ?? []).map((w) => w.code).filter((w) => !CODES.includes(w)).sort();
	if (!error && JSON.stringify(others) !== JSON.stringify(other.sort())) unexpected.push(`${c.name}: other warnings: ${others}`);
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(`${c.name}/test.js`, test(c.spec, c.what, `	kind: '${error ? 'compile-error' : result.length ? 'compile-warning' : 'compile'}',${Object.keys(c.options).length ? `\n\tcompileOptions: ${JSON.stringify(c.options)},` : ''}
	${error ? `error: { code: '${error}' }` : `warnings: ${JSON.stringify(result)}`}`));
});
{
	// a regular slot element is a DOM element, a slot element shows its content
	let html = RUNTIME;
	const slots = outs.get(CASES.length).slots.sort((/** @type {any} */ a, /** @type {any} */ b) => b.span.start - a.span.start);
	if (JSON.stringify(slots.map((/** @type {any} */ s) => s.regular)) !== '[false,true]') unexpected.push(`slot-runtime: ${JSON.stringify(slots)}`);
	for (const { span, regular } of slots) {
		const text = html.slice(span.start, span.stop);
		if (!regular) html = html.slice(0, span.start) + text.replace(/^<[^>]*>|<[^>]*>$/g, '') + html.slice(span.stop);
	}
	files.set('slot-runtime/main.svelte', `${RUNTIME}\n`);
	files.set('slot-runtime/test.js', test([SHADOW], 'A slot element in a shadow root creates a DOM slot element, another one shows its content', `	kind: 'runtime',
	html: ${JSON.stringify(html)}`));
}
{
	// attr.warning.quoted: a quoted single expression on a regular element is the unquoted form. The DOM is
	// that of `svelte-model render` for the quoted component
	const NAMES = ['data-a', 'data-b', 'aria-label', 'style'];
	const VALUES = { s: "'a'", n: 'null', t: 'true', f: 'false', u: 'undefined', z: '1', e: "''" };
	const items = (/** @type {(v: string) => string} */ q) => Object.keys(VALUES).map((v) => `<p ${NAMES.map((n) => (n === 'style' && !'nu'.includes(v) ? '' : `${n}=${q(v)}`)).join(' ').trim()}></p>`).join('');
	const quoted = items((v) => (v === 'z' ? `'{${v}}'` : `"{${v}}"`));
	const plain = items((v) => `{${v}}`);
	if (quoted.replace(/["']/g, '') !== plain) throw new Error('the two templates differ in more than the quotes');
	const asts = await runAst([quoted, plain, RUNTIME.slice(0, RUNTIME.indexOf('<p>'))].map((s) => astItem(s)), { command: { cmd: BIN, args: ['ast-int'], cwd: ROOT } });
	const [a, b, shadow] = run('render', asts.map((/** @type {any} */ x) => ({ main: 'Main', components: [{ name: 'Main', props: [], fragment: x.component.fragment }], steps: [Object.entries(VALUES)] })))
		.map((/** @type {any} */ o) => {
			const html = o.steps?.[0]?.html;
			if (typeof html !== 'string') throw new Error(`render: ${JSON.stringify(o)}`);
			return html;
		});
	if (a !== b) unexpected.push(`quoted-runtime: ${a} and ${b}`);
	// the DOM slot element of slot-runtime is that of the lowering of `slot_creates`
	if (!files.get('slot-runtime/test.js')?.includes(JSON.stringify(shadow).slice(1, -1))) unexpected.push(`slot-runtime: ${shadow}`);
	const script = `<script>\n\tlet { ${Object.entries(VALUES).map(([k, v]) => `${k} = ${v}`).join(', ')} } = $props();\n</script>\n\n`;
	files.set('quoted-runtime/main.svelte', `${script}${quoted}\n`);
	files.set('quoted-runtime/test.js', test([QUOTED], 'On a regular element a quoted single expression gives the attribute of the unquoted form', `	kind: 'runtime',
	html: ${JSON.stringify(a)}`));
	files.set('quoted-runtime-plain/main.svelte', `${script}${plain}\n`);
	files.set('quoted-runtime-plain/test.js', test([QUOTED], 'The unquoted form of quoted-runtime gives the same DOM', `	kind: 'runtime',
	html: ${JSON.stringify(b)}`));
}
if (unexpected.length) {
	console.error(unexpected.join('\n'));
	process.exit(1);
}

// ---- the files -----------------------------------------------------------------------------------
if (new Set(CASES.map((c) => c.name)).size !== CASES.length) throw new Error('two cases have the same name');
const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
if (check) {
	/** @type {string[]} */
	const problems = present.filter((f) => !files.has(f)).map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${CASES.length + 3} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${CASES.length + 3} tests written, ${kept.length} components compared with the reference`);
}
