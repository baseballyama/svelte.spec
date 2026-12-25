#!/usr/bin/env node
// Generates conformance tests from the Lean model of the accessibility diagnostics
// (formal/lean/SvelteStatic/A11y.lean, `svelte-model a11y`; spec/93-annex-d-formal/05-static.md,
// sec-annex-d-static-a11y-tests).
//
//   node tools/gen-lean-a11y-tests.js [--out DIR] [--clean] [--dry]
//
// Each family below enumerates small components that combine the parts of the rules of
// spec/92-annex-c-diagnostics/01-a11y.md: every ARIA attribute with values of every type, every
// ARIA role on elements of every interactivity, every tag name of the tables with the attributes
// and handlers that the rules read, the `type` of `input`, autocomplete values, handler names,
// the content of `a`, `button` and headings, the ancestors of `autofocus`, `figcaption`,
// `header` and `footer`, `label` descendants, `video` tracks, `figure` children, `href` values,
// `alt` texts, `tabindex` values and `svelte-ignore` comments. The model decides each component
// with `a11yCheck` (abstract syntax of the Lean front end, JavaScript facts of convert.js, the
// oracle JsText of tools/lean-check/a11y.js); the test is `compile-warning` with the model's
// warnings, or `compile` with `warnings: []` when there are none. Only the observable codes are
// asserted. Each test cites the requirements of its family together with those of the rules that
// produced its warnings. Three families vary the compile options: the custom renderer
// (a11y.scope.custom-renderer; never the empty String, whose treatment is not settled), the
// `warningFilter` option (a11y.warning-filter), and options that must not change the warnings
// (a11y.mode-independent). The components avoid every construct that has a diagnostic
// outside sec-a11y-diagnostics (elements only at the top level, with text content; no quoted
// expressions; no self-closing non-void elements).

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { a11yInputs, a11yExtras, a11yCodes, runA11y } from './lean-check/a11y.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal/lean');
const EXE = path.join(LEAN, '.lake/build/bin/svelte-model');
const args = process.argv.slice(2);
const opt = (n, d) => (args.includes(`--${n}`) ? args[args.indexOf(`--${n}`) + 1] : d);
const out = path.resolve(opt('out', path.join(ROOT, 'tests/suite/90-formal-static-a11y')));
const clean = args.includes('--clean');
const dry = args.includes('--dry');

/** @type {Array<{ name: string, source: string, co?: any, coSource?: string, spec: string[], description: string }>} */
const cases = [];
const counters = {};
const add = (family, c) => {
	const i = (counters[family] = (counters[family] ?? 0) + 1) - 1;
	cases.push({ ...c, name: `${family}-${String(i).padStart(3, '0')}` });
};

const VOID = new Set(['area', 'base', 'br', 'col', 'command', 'embed', 'hr', 'img', 'input', 'keygen', 'link', 'meta', 'param', 'source', 'track', 'wbr']);
const SCRIPT = "<script>\n\tlet { x, tag } = $props();\n\tlet v = $state('');\n\tfunction f() {}\n</script>\n\n";
/** An element written with its attributes and content (void elements have no content). */
/** Tag names whose content may not contain text (node_invalid_placement). */
const NO_TEXT = new Set(['html', 'table', 'tbody', 'tfoot', 'thead', 'tr', 'colgroup']);
const el = (tag, attrs = '', content = 'x') => {
	const a = attrs ? ` ${attrs}` : '';
	if (NO_TEXT.has(tag) && content === 'x') content = '';
	if (tag === 'svelte:element') return `<svelte:element this={tag}${a}>${content}</svelte:element>`;
	return VOID.has(tag) ? `<${tag}${a}>` : `<${tag}${a}>${content}</${tag}>`;
};
const component = (lines) => SCRIPT + lines.join('\n') + '\n';
const q = (v) => `"${v}"`;

// ---- the tables (copied from the clause; the model has its own copy in A11yTables.lean) -----
const ARIA = ['aria-activedescendant', 'aria-atomic', 'aria-autocomplete', 'aria-braillelabel', 'aria-brailleroledescription', 'aria-busy', 'aria-checked', 'aria-colcount', 'aria-colindex', 'aria-colspan', 'aria-controls', 'aria-current', 'aria-describedby', 'aria-description', 'aria-details', 'aria-disabled', 'aria-dropeffect', 'aria-errormessage', 'aria-expanded', 'aria-flowto', 'aria-grabbed', 'aria-haspopup', 'aria-hidden', 'aria-invalid', 'aria-keyshortcuts', 'aria-label', 'aria-labelledby', 'aria-level', 'aria-live', 'aria-modal', 'aria-multiline', 'aria-multiselectable', 'aria-orientation', 'aria-owns', 'aria-placeholder', 'aria-posinset', 'aria-pressed', 'aria-readonly', 'aria-relevant', 'aria-required', 'aria-roledescription', 'aria-rowcount', 'aria-rowindex', 'aria-rowspan', 'aria-selected', 'aria-setsize', 'aria-sort', 'aria-valuemax', 'aria-valuemin', 'aria-valuenow', 'aria-valuetext'];
const ABSTRACT = ['command', 'composite', 'input', 'landmark', 'range', 'roletype', 'section', 'sectionhead', 'select', 'structure', 'widget', 'window'];
const INTERACTIVE = ['alertdialog', 'button', 'cell', 'checkbox', 'columnheader', 'combobox', 'dialog', 'doc-backlink', 'doc-biblioref', 'doc-glossref', 'doc-noteref', 'grid', 'gridcell', 'link', 'listbox', 'menu', 'menubar', 'menuitem', 'menuitemcheckbox', 'menuitemradio', 'option', 'radio', 'radiogroup', 'row', 'rowheader', 'scrollbar', 'searchbox', 'slider', 'spinbutton', 'switch', 'tab', 'tablist', 'tabpanel', 'textbox', 'toolbar', 'tree', 'treegrid', 'treeitem'];
const NONINTERACTIVE = ['alert', 'application', 'article', 'banner', 'blockquote', 'caption', 'code', 'complementary', 'contentinfo', 'definition', 'deletion', 'directory', 'doc-abstract', 'doc-acknowledgments', 'doc-afterword', 'doc-appendix', 'doc-biblioentry', 'doc-bibliography', 'doc-chapter', 'doc-colophon', 'doc-conclusion', 'doc-cover', 'doc-credit', 'doc-credits', 'doc-dedication', 'doc-endnote', 'doc-endnotes', 'doc-epigraph', 'doc-epilogue', 'doc-errata', 'doc-example', 'doc-footnote', 'doc-foreword', 'doc-glossary', 'doc-index', 'doc-introduction', 'doc-notice', 'doc-pagebreak', 'doc-pagefooter', 'doc-pageheader', 'doc-pagelist', 'doc-part', 'doc-preface', 'doc-prologue', 'doc-pullquote', 'doc-qna', 'doc-subtitle', 'doc-tip', 'doc-toc', 'document', 'emphasis', 'feed', 'figure', 'form', 'graphics-document', 'graphics-object', 'graphics-symbol', 'group', 'heading', 'img', 'insertion', 'list', 'listitem', 'log', 'main', 'mark', 'marquee', 'math', 'meter', 'navigation', 'none', 'note', 'paragraph', 'presentation', 'progressbar', 'region', 'rowgroup', 'search', 'separator', 'status', 'strong', 'subscript', 'superscript', 'table', 'term', 'time', 'timer', 'tooltip'];
const ROLES = [...ABSTRACT, ...INTERACTIVE, ...NONINTERACTIVE, 'generic'];
const TAGS = ['a', 'abbr', 'address', 'area', 'article', 'aside', 'audio', 'blink', 'blockquote', 'body', 'br', 'button', 'canvas', 'caption', 'code', 'datalist', 'dd', 'del', 'details', 'dfn', 'dialog', 'dir', 'div', 'dl', 'dt', 'em', 'embed', 'fieldset', 'figcaption', 'figure', 'footer', 'form', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'header', 'hr', 'html', 'iframe', 'img', 'input', 'ins', 'keygen', 'label', 'legend', 'li', 'link', 'main', 'mark', 'marquee', 'math', 'menu', 'menuitem', 'meta', 'meter', 'nav', 'object', 'ol', 'optgroup', 'option', 'output', 'p', 'pre', 'progress', 'ruby', 'section', 'select', 'span', 'strong', 'sub', 'summary', 'sup', 'table', 'tbody', 'td', 'textarea', 'tfoot', 'th', 'thead', 'time', 'tr', 'track', 'ul', 'video', 'svelte:element', 'my-element'];
const HANDLERS = ['keypress', 'keydown', 'keyup', 'click', 'contextmenu', 'dblclick', 'drag', 'dragend', 'dragenter', 'dragexit', 'dragleave', 'dragover', 'dragstart', 'drop', 'mousedown', 'mouseenter', 'mouseleave', 'mousemove', 'mouseout', 'mouseover', 'mouseup', 'pointerdown', 'pointerup', 'pointermove', 'pointerenter', 'pointerleave', 'pointerover', 'pointerout', 'pointercancel', 'touchstart', 'touchend', 'touchmove', 'touchcancel', 'focus', 'blur', 'focusin', 'focusout', 'input', 'Click', 'clickcapture'];

// ---- ARIA attributes and their values (sec-a11y-aria-checks, sec-a11y-aria-value) -------------
{
	const values = ['', 'true', 'false', 'mixed', 'TRUE', '0', '1', '-1', '2.0', '1.5', '1e2', ' 0x1F ', 'Infinity', 'abc', 'page', 'PAGE', 'copy move', ' copy', 'copy  move', 'additions text', 'inline', 'x y', 'ﬃ', 'İnline', 'lin\u212A'];
	for (const n of [...ARIA, 'aria-labeledby', 'aria-', 'ARIA-HIDDEN', 'Aria-Checked', 'aria-\u212Aeyshortcuts']) {
		const lines = [...values.map((v) => el('div', `${n}=${q(v)}`)), el('div', n), el('div', `${n}={x}`)];
		add('aria', { source: component(lines), spec: ['a11y.aria-attributes', 'a11y.unknown-aria-attribute', 'a11y.attr.lowercase-name', 'a11y.attr.dynamic'], description: `the attribute ${n} with values of every type` });
	}
	for (const tag of ['meta', 'h1', 'h6', 'svelte:element', 'button', 'input']) {
		const lines = ['aria-hidden="false"', 'aria-hidden', 'aria-activedescendant="a"', 'aria-activedescendant="a" tabindex="-1"', 'aria-activedescendant="a" {...x}', 'aria-labeledby="a"'].map((a) => el(tag, a));
		add('aria', { source: component(lines), spec: ['a11y.aria-attributes', 'a11y.hidden', 'a11y.aria-activedescendant'], description: `ARIA attributes on ${tag}` });
	}
}

// ---- roles on elements of every interactivity (sec-a11y-role-checks, sec-a11y-interaction-checks) -
{
	const hosts = (r) => [
		el('div', `role=${q(r)}`),
		el('div', `role=${q(r)} onclick={f} onkeydown={f}`),
		el('span', `role=${q(r)} onclick={f}`),
		el('div', `role=${q(r)} onmousedown={f} tabindex="0"`),
		el('div', `role=${q(r)} onclick={f} aria-disabled="true"`),
		el('button', `role=${q(r)}`),
		el('li', `role=${q(r)}`),
		el('ul', `role=${q(r)}`, ''),
		el('input', `role=${q(r)} type="checkbox"`),
		el('h1', `role=${q(r)}`),
		el('a', `href="/a" role=${q(r)}`),
		el('section', `aria-label="s" role=${q(r)} onclick={f}`),
		el('header', `role=${q(r)}`),
		el('footer', `role=${q(r)}`),
		el('td', `role=${q(r)} onclick={f}`),
		el('th', `scope="row" role=${q(r)}`),
		el('fieldset', `role=${q(r)}`),
		el('svelte:element', `role=${q(r)} onclick={f}`)
	];
	for (const r of [...ROLES, 'bogus', 'Button', 'button link', 'switch checkbox', 'bogus widget', 'WIDGET', '  ', ' button', 'linKk', 'button link']) {
		add('role', { source: component(hosts(r)), spec: ['a11y.role.tokens', 'a11y.role.effective', 'a11y.scope.svelte-element'], description: `the role ${JSON.stringify(r)} on elements of every interactivity` });
	}
}

// ---- tag names of the tables (sec-a11y-implicit-roles, sec-a11y-interactivity, sec-a11y-element-sets) -
{
	const variants = ['', 'onclick={f}', 'onmousedown={f} onkeydown={f}', 'tabindex="0"', 'tabindex="-1" onclick={f}', 'tabindex', 'aria-checked="true"', 'aria-label="l" aria-sort="none"', 'role="presentation" onclick={f}', 'role="button" onclick={f}', 'role="listbox"', 'role="gridcell"', 'autofocus', 'scope="col"', 'accesskey="k"', 'alt="a" title="t"', 'href="/"', '{...x}'];
	for (const t of TAGS) {
		add('element', { source: component(variants.map((v) => el(t, v))), spec: ['a11y.scope.elements', ...(t === 'svelte:element' ? ['a11y.scope.svelte-element'] : [])], description: `the element ${t} with the attributes and handlers that the rules read` });
	}
}

// ---- input types (sec-a11y-implicit-roles, a11y.redundant-role, a11y.missing-attribute.input-image) -
{
	for (const t of [null, '', 'button', 'image', 'reset', 'submit', 'checkbox', 'radio', 'range', 'number', 'email', 'tel', 'text', 'url', 'search', 'hidden', 'BUTTON', 'date', '{x}']) {
		const ty = t === null ? '' : t === '{x}' ? 'type={x}' : `type=${q(t)}`;
		const lines = ['', 'list="l"', 'role="button"', 'role="textbox"', 'role="combobox" list="l"', 'role="searchbox"', 'role="checkbox"', 'role="slider"', 'alt="a"', 'aria-label="a"', 'autocomplete="on"', 'autocomplete="nope"', 'onclick={f}', 'aria-checked="true"'].map((v) => el('input', [ty, v].filter(Boolean).join(' ')));
		lines.push(el('menuitem', ty ? ty : '', 'x'), el('menuitem', [ty, 'role="menuitem"'].filter(Boolean).join(' ')), el('menuitem', [ty, 'role="menuitemcheckbox"'].filter(Boolean).join(' ')));
		add('input', { source: component(lines), spec: ['a11y.redundant-role'], description: `input and menuitem elements with the type ${t === null ? '(none)' : JSON.stringify(t)}` });
	}
}

// ---- autocomplete (sec-a11y-isvalidautocomplete, a11y.autocomplete) -----------------------------
{
	const values = ['', ' ', 'on', 'ON', 'off', 'name', 'section-a name', 'section-a shipping street-address', 'billing tel', 'home tel', 'work email webauthn', 'name webauthn', 'webauthn', 'shipping', 'section-x', 'foo', 'name name', 'tel home', '  name  ', 'cc-csc', 'Section-Blue Shipping Name', 'home', 'mobile tel-local-suffix', 'shipping home email', 'section- name', 'name ', 'NAME\tWEBAUTHN', 'ſection-a name', 'impp webauthn x'];
	const chunks = [values.slice(0, 15), values.slice(15)];
	chunks.forEach((vs, i) => {
		const lines = vs.map((v) => el('input', `type="text" autocomplete=${q(v)}`));
		if (i === 0) lines.push(el('input', 'type="text" autocomplete'), el('input', 'type="text" autocomplete={x}'), el('input', 'autocomplete="foo"'), el('input', 'type={x} autocomplete="foo" {...x}'), el('div', 'autocomplete="foo"'));
		add('autocomplete', { source: component(lines), spec: ['a11y.autocomplete'], description: 'autocomplete values' });
	});
}

// ---- handler names (sec-a11y-handler-classes, a11y.attr.handlers) -------------------------------
{
	for (const h of HANDLERS) {
		const lines = [
			el('div', `on${h}={f}`),
			el('div', `role="button" on${h}={f}`),
			el('div', `role="presentation" on${h}={f}`),
			el('li', `on${h}={f}`),
			el('button', `on${h}={f}`),
			el('div', `aria-hidden="true" on${h}={f}`),
			...(h === 'focus' || h === 'blur' ? [] : [el('div', `on${h}={f} onfocus={f} onblur={f}`)]),
			el('svelte:element', `on${h}={f}`)
		];
		add('handler', { source: component(lines), spec: ['a11y.attr.handlers'], description: `the handler name ${h}` });
	}
	// legacy `on:` directives (Annex B), in legacy mode
	const legacy = ['<script>\n\tfunction f() {}\n</script>\n', el('div', 'on:click={f}'), el('div', 'on:click|once={f}'), el('div', 'on:click'), el('div', 'on:mouseover={f} on:focus={f}'), el('div', 'on:mouseout={f}'), el('div', 'on:keydown={f} on:click={f}'), ''].join('\n');
	add('handler', { source: legacy, spec: ['a11y.attr.handlers'], description: 'handler names of legacy on: directives' });
}

// ---- content (sec-a11y-hascontent, a11y.consider-explicit-label, a11y.missing-content) ---------
{
	const contents = ['', ' ', '&nbsp;', 'text', '<img alt="x">', '<img src="s" alt>', '<img src="s" title="t">', '<span></span>', '<span>x</span>', '<span popover>x</span>', '<span popover></span>', '{x}', '<!-- c -->', '<selectedcontent></selectedcontent>', '<svelte:element this={tag}></svelte:element>', '<svelte:element this={tag}>x</svelte:element>', '{#if x}a{/if}', '{@html x}', '<i><b></b></i>', '<i><b>x</b></i>'];
	for (const [tag, attrs] of [['a', 'href="/"'], ['button', ''], ['h1', ''], ['h6', ''], ['a', 'href="/" aria-hidden="true"'], ['button', 'inert'], ['button', 'inert={x}'], ['h2', 'contenteditable bind:innerHTML={v}'], ['h3', 'contenteditable'], ['h4', 'title="t"']]) {
		add('content', { source: component(contents.map((c) => el(tag, attrs, c))), spec: ['a11y.consider-explicit-label', 'a11y.missing-content'], description: `the content of ${tag} ${attrs}`.trim() });
	}
}

// ---- ancestors (sec-a11y-closestancestor) ------------------------------------------------------
{
	const wraps = [
		['none', (s) => s],
		['dialog', (s) => `<dialog>${s}</dialog>`],
		['div in dialog', (s) => `<dialog><div>${s}</div></dialog>`],
		['section', (s) => `<section>${s}</section>`],
		['article', (s) => `<article>${s}</article>`],
		['div in section', (s) => `<section><div>${s}</div></section>`],
		['figure', (s) => `<figure>${s}</figure>`],
		['span in figure', (s) => `<figure><span>${s}</span></figure>`],
		['svelte:element', (s) => `<svelte:element this={tag}>${s}</svelte:element>`],
		['if block in dialog', (s) => `<dialog>{#if x}${s}{/if}</dialog>`],
		['each block in section', (s) => `<section>{#each [1] as i}${s}{/each}</section>`],
		['snippet in figure', (s) => `<figure>{#snippet sn()}${s}{/snippet}{@render sn()}</figure>`],
		['svelte:boundary in article', (s) => `<article><svelte:boundary>${s}</svelte:boundary></article>`],
		['template with shadowrootmode and slot in dialog', (s) => `<dialog><template shadowrootmode="open"><slot>${s}</slot></template></dialog>`]
	];
	for (const [name, w] of wraps) {
		const inner = [el('input', 'autofocus'), el('div', 'autofocus'), el('figcaption', ''), el('header', 'role="banner"'), el('footer', 'role="contentinfo"'), el('dialog', 'autofocus')].join('');
		add('ancestor', { source: component([w(inner)]), spec: ['a11y.autofocus', 'a11y.figcaption-parent', 'a11y.redundant-role.nested'], description: `rules of the closest element ancestor inside: ${name}` });
	}
}

// ---- label (sec-a11y-haslabelable, a11y.label-control) -------------------------------------------
{
	const descendants = ['', 'text', '<input>', '<span><input></span>', '{#if x}<select></select>{/if}', '<svelte:element this={tag}></svelte:element>', '{@render x()}', '<keygen>', '<meter></meter>', '<output></output>', '<progress></progress>', '<textarea></textarea>', '<button>b</button>', '<img alt="a">', '{@html x}', '<my-element></my-element>', '{#snippet s()}<input>{/snippet}', '<BUTTON>b</BUTTON>'];
	const lines = [...descendants.map((d) => el('label', '', d)), el('label', 'for="i"', ''), el('label', '{...x}', '')];
	add('label', { source: component(lines), spec: ['a11y.label-control'], description: 'label elements with and without labelable descendants' });
	// a slot element cannot be in a component with a render tag (slot_snippet_conflict)
	const slots = ['<slot></slot>', '<span><slot name="s"></slot></span>', '<template shadowrootmode="open"><slot></slot></template>'];
	add('label', { source: '<script>\n\texport let x;\n</script>\n\n' + slots.map((d) => el('label', '', d)).join('\n') + '\n{x}\n', spec: ['a11y.label-control'], description: 'label elements with slot descendants (legacy mode)' });
}

// ---- video (a11y.media-caption) ------------------------------------------------------------------
{
	const videos = [
		['src="v"', ''],
		['src="v"', '<track kind="captions">'],
		['src="v"', '<track kind="subtitles">'],
		['src="v"', '<track>'],
		['src="v"', '<track kind={x}>'],
		['src="v"', '<track {...x}>'],
		['src="v"', '<track kind="subtitles"><track kind="captions">'],
		['src="v"', '{#if x}<track kind="captions">{/if}'],
		['src="v"', '<track KIND="captions">'],
		['src="v" muted', ''],
		['src="v" muted={x}', ''],
		['src="v" aria-hidden="true"', ''],
		['src="v" aria-hidden="false"', ''],
		['src="v" aria-hidden={x}', ''],
		['', ''],
		['src={x}', ''],
		['src="v" {...x}', '']
	];
	add('media', { source: component(videos.map(([a, c]) => el('video', a, c))), spec: ['a11y.media-caption'], description: 'video elements with tracks and attributes' });
	add('media', { source: component([el('audio', 'src="a"', ''), el('svelte:element', 'src="v"', '')]), spec: ['a11y.media-caption'], description: 'elements other than video with src' });
}

// ---- figure children (a11y.figcaption-index) -----------------------------------------------------
{
	const figs = ['<figcaption>c</figcaption><img src="a" alt="a">', '<img src="a" alt="a"><figcaption>c</figcaption>', '<img src="a" alt="a"><figcaption>c</figcaption><p>p</p>', ' <figcaption>c</figcaption> ', 'text<figcaption>c</figcaption>text', '&nbsp;<figcaption>c</figcaption>&nbsp;', '&#12;<figcaption>c</figcaption><p>p</p>', '<!-- c --><figcaption>c</figcaption><!-- d -->', '<p>p</p><figcaption>c</figcaption><figcaption>d</figcaption><p>p</p>', '<figcaption>c</figcaption><p>p</p><figcaption>d</figcaption>', '{x}<figcaption>c</figcaption>{x}', '{#if x}<figcaption>c</figcaption>{/if}<p>p</p>', '<p>p</p><FIGCAPTION>c</FIGCAPTION><p>p</p>', '\n\t<figcaption>c</figcaption>\n\t<p>p</p>\n', '<p>p</p>\r<figcaption>c</figcaption>\r<p>p</p>'];
	add('figure', { source: component(figs.map((c) => el('figure', '', c))), spec: ['a11y.figcaption-index'], description: 'figure elements with figcaption at various positions' });
}

// ---- href values (a11y.invalid-attribute, a11y.missing-attribute.href) ----------------------------
{
	const as = ['href=""', 'href="#"', 'href="javascript:void(0)"', 'href=" JavaScript:x"', 'href="-javascript:"', 'href="_javascript:"', 'href="java script:"', 'href="/x"', 'href="#a"', 'href={x}', 'href', 'xlink:href=""', 'xlink:href="#"', 'href="/x" xlink:href="#"', '', 'id="i"', 'id=""', 'id', 'id={x}', 'name="n"', 'aria-disabled="true"', 'aria-disabled="TRUE"', '{...x}', 'HREF="#"'];
	add('href', { source: component(as.map((a) => el('a', a))), spec: ['a11y.invalid-attribute', 'a11y.missing-attribute.href'], description: 'a elements with href values' });
	add('href', { source: component([el('area', 'href=""'), '<svg><use xlink:href=""></use><a href="#">x</a></svg>']), spec: ['a11y.invalid-attribute'], description: 'href on elements other than a, and a in SVG' });
}

// ---- alt texts (a11y.img-redundant-alt) ---------------------------------------------------------
{
	const alts = ['image', 'Picture of me', 'photograph', 'a photo.', 'PHOTO', 'my_photo', 'photo1', '-photo-', 'images', 'ímage', 'photoé', '', ' '];
	const lines = [...alts.map((a) => el('img', `src="s" alt=${q(a)}`)), el('img', 'src="s" alt="photo" aria-hidden'), el('img', 'src="s" alt="photo" aria-hidden=""'), el('img', 'src="s" alt="photo" aria-hidden="true"'), el('img', 'src="s" alt="photo" aria-hidden={x}'), el('img', 'src="s" alt={x}'), el('img', 'src="s" alt="photo" {...x}')];
	add('img-alt', { source: component(lines), spec: ['a11y.img-redundant-alt'], description: 'img elements with alt texts' });
	// `aria-hidden="false"` does not hide the element (sec-annex-f-img-alt-aria-hidden-false)
	add('img-alt', { source: component([el('img', 'src="s" alt="photo" aria-hidden="false"')]), spec: ['a11y.img-redundant-alt'], description: 'an img element with a redundant alt text and aria-hidden="false"' });
}

// ---- tabindex values (a11y.positive-tabindex, a11y.noninteractive-tabindex) ----------------------
{
	const vs = ['0', '1', '-1', ' 2 ', '0x10', 'abc', '', '1.5', '-0', 'Infinity', '1e3', '٣'];
	const lines = [...vs.map((v) => el('div', `tabindex=${q(v)}`)), el('div', 'tabindex'), el('div', 'tabindex={x}'), ...vs.map((v) => el('button', `tabindex=${q(v)}`)), el('div', 'role="button" tabindex="0"'), el('svelte:element', 'tabindex="0"')];
	add('tabindex', { source: component(lines), spec: ['a11y.positive-tabindex', 'a11y.noninteractive-tabindex'], description: 'tabindex values' });
}

// ---- svelte-ignore comments (a11y.ignore) in both modes ------------------------------------------
{
	const bodies = [
		'<!-- svelte-ignore a11y_missing_attribute -->\n<img src="a">',
		'<!-- svelte-ignore a11y-missing-attribute -->\n<img src="a">',
		'<!-- svelte-ignore a11y_missing_attribute a11y_distracting_elements -->\n<marquee><img src="a"></marquee>',
		'<!-- svelte-ignore a11y_missing_attribute, a11y_distracting_elements -->\n<marquee><img src="a"></marquee>',
		'<!-- svelte-ignore a11y_figcaption_index -->\n<figure><p>p</p><figcaption>c</figcaption><p>p</p></figure>',
		'<figure><p>p</p><!-- svelte-ignore a11y_figcaption_index --><figcaption>c</figcaption><p>p</p></figure>',
		'<!-- svelte-ignore a11y_missing_attribute -->\ntext\n<img src="a">',
		'<!-- svelte-ignore a11y_missing_attribute -->\n<div></div>\n<img src="a">',
		'<!-- svelte-ignore a11y_missing_attribute -->\n{#if x}<img src="a">{/if}',
		'<!-- svelte-ignore a11y-structure -->\n<figcaption>c</figcaption>'
	];
	for (const runes of [true, false]) {
		for (const b of bodies) {
			// in runes mode a code written with dashes is reported with `legacy_code`, which the model does not decide
			if (runes && /svelte-ignore a11y-/.test(b)) continue;
			const src = (runes ? '<script>\n\tlet { x } = $props();\n</script>\n\n' : '<script>\n\texport let x;\n</script>\n\n') + b + '\n{x}\n';
			add('ignore', { source: src, spec: ['a11y.ignore'], description: `svelte-ignore comments in ${runes ? 'runes' : 'legacy'} mode` });
		}
	}
}

// ---- other combinations of the attribute model and the element checks -------------------------
{
	const groups = [
		['exact and lowercased names of role', ['a11y.attr.exact-name', 'a11y.attr.lowercase-name', 'a11y.role.effective'], [el('div', 'ROLE="button" onclick={f}'), el('div', 'Role="presentation" onclick={f}'), el('div', 'role="button" ROLE="link"'), el('li', 'ROLE="listitem"')]],
		['event attribute forms', ['a11y.attr.handlers'], [el('div', 'onclick="{f}"'), el('div', '{onclick}'), el('div', 'onclick={() => {}}'), el('div', 'onclick={f} onkeyup={f}'), el('div', 'onmouseover={f} onfocusin={f}'), el('div', 'onmouseout={f} onfocusout={f}')]],
		['role values that are empty, dynamic or absent', ['a11y.attr.dynamic', 'a11y.role.effective'], [el('div', 'role="" onclick={f}'), el('div', 'role=" " onclick={f}'), el('div', 'role={x} onclick={f}'), el('div', 'role onclick={f}'), el('div', 'role="{x}" onclick={f}'), el('div', 'role="a{x}" onclick={f}')]],
		['supported properties of explicit, implicit and abstract roles', ['a11y.attr.exact-name', 'a11y.role.effective'], [el('div', 'role="none" aria-label="x"'), el('div', 'role="widget" aria-checked="true"'), el('div', 'role="doc-pullquote" aria-hidden="true"'), el('svelte:element', 'role="presentation" aria-label="l"'), el('button', 'aria-description="d"'), el('mark', 'aria-description="d"'), el('li', 'ARIA-REQUIRED="true"'), el('div', 'role="bogus" aria-checked="true"'), el('div', 'role="switch" aria-checked="true" aria-required="true"'), el('input', 'type="checkbox" aria-pressed="true"'), el('h1', 'aria-level="2" aria-checked="x"')]],
		['SVG and MathML elements', [], ['<svg><a href="#">x</a><g onclick={f}></g><a>x</a><circle role="button" tabindex="-1"></circle><title>t</title></svg>', '<math><mi onclick={f}>x</mi><mrow role="presentation"></mrow></math>']],
		['hidden, disabled and spread elements', [], [el('div', 'role="button" onclick={f} aria-hidden="true"'), el('div', 'role="button" onclick={f} aria-hidden={x}'), el('div', 'role="button" onclick={f} aria-hidden'), el('div', 'role="button" onclick={f} disabled'), el('div', 'role="button" onclick={f} disabled=""'), el('div', 'role="button" onclick={f} disabled="false"'), el('div', 'role="button" onclick={f} disabled={x}'), el('div', 'role="button" onclick={f} aria-disabled="TRUE"'), el('div', 'role="button" onclick={f} {...x}'), el('input', 'type="hidden" onclick={f} role="presentation"')]],
		['custom elements', [], [el('my-element', 'role="button" onclick={f}'), el('my-element', 'onclick={f}'), el('my-element', 'aria-hidden="yes"'), el('my-element', 'scope="row"')]],
		['contenteditable and interactions', [], [el('div', 'contenteditable onclick={f} role="article"'), el('p', 'contenteditable onclick={f}'), el('p', 'onclick={f}'), el('p', 'onclick={f} role="note"'), el('article', 'onkeydown={f}'), el('section', 'aria-labelledby="s" onclick={f}'), el('section', 'onclick={f}')]],
		['special elements and their children', ['a11y.scope.not-components'], ['<svelte:head><meta aria-hidden="true"><link href="x" rel="icon" role="button"></svelte:head>', '<svelte:boundary><img src="a"></svelte:boundary>', '{#snippet s()}<img src="a">{/snippet}{@render s()}', '{#each [1] as i}<img src="a">{:else}<img src="b">{/each}', '{#await x}<img src="a">{:then y}<img src="b">{:catch e}<img src="c">{/await}', '{#key x}<img src="a">{/key}']],
		['components are not checked', ['a11y.scope.not-components'], ['<x.Widget role="bogus" onclick={f} tabindex="1" aria-hidden="yes">x</x.Widget>', '<svelte:boundary><x.Img src="a"></x.Img></svelte:boundary>']],
		['nested elements', [], [el('div', '', '<img src="a"><span><img src="b"></span>'), el('figure', '', '<img src="a" alt="a"><div><figcaption>c</figcaption></div>'), el('section', '', '<header role="banner">x</header><footer role="contentinfo">y</footer>'), el('section', '', '<div><header role="banner">x</header></div>')]]
	];
	for (const [name, extra, lines] of groups) {
		// the shorthand `{onclick}` needs a binding named `onclick` (attribute_global_event_reference otherwise)
		const source = component(lines).replace('\tfunction f() {}\n', '\tfunction f() {}\n\tconst onclick = f;\n');
		add('misc', { source, spec: ['a11y.scope.elements', ...extra], description: name });
	}
}

// ---- compile options (a11y.scope.custom-renderer, a11y.warning-filter, a11y.mode-independent) ----
{
	// a component without `svelte-ignore` comments and without runes or legacy syntax
	const body = [el('img', 'src="a"'), el('div', 'onclick={() => {}}'), el('a', 'href="#"'), el('h1', '', ''), el('div', 'role="button"', 'x'), el('marquee', '')].join('\n') + '\n';
	// the experimental.customRenderer option and the customRenderer attribute of <svelte:options>
	const renderers = [
		['the option is unset', '', undefined, undefined],
		['the option is true', '', { experimental: { customRenderer: true } }, undefined],
		['the option names a renderer module', '', { experimental: { customRenderer: 'my-renderer' } }, undefined],
		['a function that returns a renderer module', '', { experimental: { customRenderer: () => 'my-renderer' } }, "{ experimental: { customRenderer: () => 'my-renderer' } }"],
		['a function that returns null', '', { experimental: { customRenderer: () => null } }, '{ experimental: { customRenderer: () => null } }'],
		['the option is true and <svelte:options> names a renderer module', '<svelte:options customRenderer="my-renderer" />\n', { experimental: { customRenderer: true } }, undefined],
		['the option is true and <svelte:options> names a renderer module with an expression', "<svelte:options customRenderer={'my-renderer'} />\n", { experimental: { customRenderer: true } }, undefined],
		['the option names a renderer module and <svelte:options> overrides it with null', '<svelte:options customRenderer={null} />\n', { experimental: { customRenderer: 'my-renderer' } }, undefined]
	];
	for (const [name, opts, co, coSource] of renderers) {
		add('renderer', { source: opts + body, co, coSource, spec: ['a11y.scope.custom-renderer'], description: `custom renderers: ${name}` });
	}
	// warningFilter
	const filters = [
		["(warning) => warning.code !== 'a11y_missing_attribute'", (w) => w.code !== 'a11y_missing_attribute'],
		["(warning) => !warning.code.startsWith('a11y_click')", (w) => !w.code.startsWith('a11y_click')],
		['() => false', () => false],
		['() => true', () => true]
	];
	for (const [src, f] of filters) {
		add('filter', { source: body, co: { warningFilter: f }, coSource: `{ warningFilter: ${src} }`, spec: ['a11y.warning-filter'], description: `the warningFilter ${src}` });
	}
	// compile options that do not change the warnings
	for (const co of [{ runes: true }, { runes: false }, { customElement: true }, { experimental: { async: true } }, { css: 'injected' }, { runes: true, customElement: true, experimental: { async: true } }]) {
		add('options', { source: body, co, spec: ['a11y.mode-independent'], description: `the compile options ${JSON.stringify(co)}` });
	}
}

// ---- decide and write -----------------------------------------------------------------------------
const codes = a11yCodes(LEAN);
const inputs = await a11yInputs(cases.map((c) => ({ source: c.source, co: c.co ?? {} })));
const kept = cases.map((c, i) => ({ c, input: inputs[i] })).filter((x) => x.input);
const results = runA11y(EXE, kept.map(({ c, input }) => ({ ...input, ...a11yExtras(input.component, c.co ?? {}, codes) })), LEAN);
const files = [];
let warnTests = 0;
let compileTests = 0;
kept.forEach(({ c }, i) => {
	const r = results[i];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	const ws = r.warnings.map((w) => w.code).sort();
	const reqs = [...new Set(r.warnings.map((w) => w.rule))].sort();
	const spec = [...new Set([...c.spec, ...reqs])].sort();
	const kind = ws.length ? 'compile-warning' : 'compile';
	if (ws.length) warnTests++;
	else compileTests++;
	const test = [
		'// Generated by tools/gen-lean-a11y-tests.js from the Lean model of the accessibility diagnostics',
		`// (formal/lean/SvelteStatic/A11y.lean, Annex D, \`a11y\`; mode ${r.mode}). Do not edit: regenerate.`,
		"import { defineTest } from '#harness';",
		'',
		'export default defineTest({',
		`\tspec: ${JSON.stringify(spec)},`,
		`\tdescription: ${JSON.stringify(c.description + ' (generated from the Lean model)')},`,
		`\tkind: '${kind}',`,
		...(c.co ? [`\tcompileOptions: ${c.coSource ?? JSON.stringify(c.co)},`] : []),
		`\twarnings: ${JSON.stringify(ws)}`,
		'});',
		''
	].join('\n');
	files.push([c.name, c.source, test]);
});

console.log(`${cases.length} cases, ${kept.length} decided (${cases.length - kept.length} rejected by the Lean grammar): ${warnTests} compile-warning, ${compileTests} compile`);
if (dry) process.exit(0);
if (clean) fs.rmSync(out, { recursive: true, force: true });
for (const [name, source, test] of files) {
	const dir = path.join(out, name);
	fs.mkdirSync(dir, { recursive: true });
	fs.writeFileSync(path.join(dir, 'main.svelte'), source);
	fs.writeFileSync(path.join(dir, 'test.js'), test);
}
