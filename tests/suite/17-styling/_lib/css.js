// Helpers for tests of injected style sheets (spec/17-styling/06-css-output.md).
// The text of an injected style sheet is implementation-defined (Annex E, sec-annex-e-styling-list),
// so the tests never match it with regular expressions: they apply it to markup and read computed
// styles instead.

/**
 * The contents of the `style` elements in a server-rendered HTML string.
 * @param {string} html
 */
export function serverStyleTexts(html) {
	return [...html.matchAll(/<style\b[^>]*>([\s\S]*?)<\/style>/g)].map((m) => m[1]);
}

/**
 * Applies the style sheets `css` to `markup` in a temporary shadow tree of the global document and
 * returns the computed value of `property` for the first element that matches `selector`. This
 * works for style sheets taken from documents without a browsing context (in jsdom, documents
 * created by `createHTMLDocument` have no CSSOM).
 * @param {Document} document the global document
 * @param {string[]} css
 * @param {string} markup
 * @param {string} selector
 * @param {string} property
 */
export function probe(document, css, markup, selector, property) {
	const host = document.createElement('div');
	document.body.append(host);
	try {
		const root = host.attachShadow({ mode: 'open' });
		for (const text of css) {
			const style = document.createElement('style');
			style.textContent = text;
			root.append(style);
		}
		const wrapper = document.createElement('div');
		wrapper.innerHTML = markup;
		root.append(wrapper);
		const el = root.querySelector(selector);
		if (!el) throw new Error(`probe: no element matches ${selector}`);
		return /** @type {any} */ (document.defaultView?.getComputedStyle(el))[property];
	} finally {
		host.remove();
	}
}

/**
 * Applies the style sheets of a server-rendered `head` (the component must be compiled with
 * `css: "injected"`) to the server-rendered body `html` in a temporary shadow tree of the global
 * document, and calls `fn` with the root of that tree and a function returning computed styles.
 * Used by the server mode of tests that check which elements bear the scope: the scope is
 * observed through the rules of the component, never through the scope class name.
 * @template T
 * @param {Document} document the global document
 * @param {string} head
 * @param {string} html
 * @param {(root: ShadowRoot, cs: (el: Element) => CSSStyleDeclaration) => T} fn
 * @returns {T}
 */
export function withServerStyles(document, head, html, fn) {
	const host = document.createElement('div');
	document.body.append(host);
	try {
		const root = host.attachShadow({ mode: 'open' });
		for (const text of serverStyleTexts(head)) {
			const style = document.createElement('style');
			style.textContent = text;
			root.append(style);
		}
		const wrapper = document.createElement('main');
		wrapper.innerHTML = html;
		root.append(wrapper);
		const win = /** @type {Window} */ (document.defaultView);
		return fn(root, (el) => win.getComputedStyle(el));
	} finally {
		host.remove();
	}
}
