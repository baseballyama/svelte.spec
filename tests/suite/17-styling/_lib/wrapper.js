// Helpers for tests of custom property wrappers (spec/17-styling/08-custom-properties.md).
// White space around the declarations of a wrapper's `style` attribute is implementation-defined
// (Annex E, sec-annex-e-styling-list), so the tests never compare that attribute verbatim.

/**
 * Parses server output with the HTML parser of the global document, so that the form of the
 * attributes in the text (quoting, character references) does not matter.
 * @param {string} html
 */
function parse(html) {
	const template = globalThis.document.createElement('template');
	template.innerHTML = html;
	return template.content;
}

/**
 * The wrapper elements of a parsed fragment: `svelte-css-wrapper` and `g` elements with a `style`
 * attribute, in document order.
 * @param {ParentNode} root
 */
function wrappers(root) {
	return [...root.querySelectorAll('svelte-css-wrapper, g')].filter((el) => el.hasAttribute('style'));
}

/**
 * The declarations of the `style` attribute of each wrapper element in server output, in document
 * order, each trimmed, without empty entries.
 * @param {string} html
 * @returns {string[][]}
 */
export function serverDecls(html) {
	return wrappers(parse(html)).map((el) =>
		/** @type {string} */ (el.getAttribute('style'))
			.split(';')
			.map((s) => s.trim())
			.filter(Boolean)
	);
}

/**
 * Server output with the `style` attributes of wrapper elements removed (re-serialized; compare it
 * with `assert.htmlEqual`).
 * @param {string} html
 */
export function stripServer(html) {
	const root = parse(html);
	for (const el of wrappers(root)) el.removeAttribute('style');
	const div = globalThis.document.createElement('div');
	div.append(root);
	return div.innerHTML;
}

/**
 * The inner HTML of an element with the `style` attributes of wrapper elements removed.
 * @param {Element} el
 */
export function stripClient(el) {
	const clone = /** @type {Element} */ (el.cloneNode(true));
	for (const w of clone.querySelectorAll('svelte-css-wrapper, g')) w.removeAttribute('style');
	return clone.innerHTML;
}

/**
 * The declarations of the inline style of an element, as `name: value` strings, in order.
 * @param {Element} el
 */
export function clientDecls(el) {
	const style = /** @type {HTMLElement} */ (el).style;
	return [...style].map((name) => `${name}: ${style.getPropertyValue(name)}`);
}
