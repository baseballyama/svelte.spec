/**
 * HTML normalization for `assert.htmlEqual`.
 *
 * Adapted from svelte/packages/svelte/tests/html_equal.js
 * (https://github.com/sveltejs/svelte), Copyright (c) 2016-2025 Svelte Contributors, MIT License.
 *
 * Normalization: comments are removed, runs of whitespace collapse to one space, leading and
 * trailing whitespace of an element's content is trimmed, whitespace-only text between elements
 * becomes a line break, attributes are sorted by name, text directly inside SVG elements other
 * than `<text>`/`<tspan>` is dropped, and CSS scoping classes (as identified by the adapter's
 * `isScopingClass`) are removed from `class` attributes (the attribute is dropped if nothing is
 * left). Empty `style` attributes are dropped (an artifact of the Web Animations polyfill).
 */
import assert from 'node:assert/strict';

const ELEMENT_NODE = 1;
const TEXT_NODE = 3;
const COMMENT_NODE = 8;

/** @type {(name: string) => boolean} */
let is_scoping_class = () => false;

/** @param {(name: string) => boolean} fn */
export function setScopingClassPredicate(fn) {
	is_scoping_class = fn;
}

/**
 * @param {Element} node
 * @param {Document} document
 */
function clean_children(node, document) {
	/** @type {ChildNode | null} */
	let previous = null;
	let has_element_children = false;
	const template =
		node.nodeName.toUpperCase() === 'TEMPLATE' ? /** @type {HTMLTemplateElement} */ (node) : undefined;

	if (template) {
		const div = document.createElement('div');
		div.append(template.content);
		node = div;
	}

	const attributes = Array.from(node.attributes).sort((a, b) => (a.name < b.name ? -1 : 1));

	for (const attr of attributes) {
		if (attr.name !== 'xmlns') node.removeAttribute(attr.name);
	}

	for (let { name, value } of attributes) {
		// the Web Animations polyfill emulates animations with inline styles, which leaves `style=""`
		// behind; browsers do not, so an empty style attribute is not significant
		if (name === 'style' && value.trim() === '') continue;
		if (name === 'class') {
			const classes = value.split(/\s+/).filter(Boolean);
			const kept = classes.filter((c) => !is_scoping_class(c));
			if (kept.length !== classes.length) {
				if (kept.length === 0) continue;
				value = kept.join(' ');
			}
		}
		node.setAttribute(name, value);
	}

	for (const child of [...node.childNodes]) {
		if (child.nodeType === TEXT_NODE) {
			let text = /** @type {Text} */ (child);

			if (
				node.namespaceURI === 'http://www.w3.org/2000/svg' &&
				node.tagName !== 'text' &&
				node.tagName !== 'tspan'
			) {
				node.removeChild(child);
				continue;
			}

			text.data = text.data.replace(/[^\S]+/g, ' ');

			if (previous && previous.nodeType === TEXT_NODE) {
				const prev = /** @type {Text} */ (previous);
				prev.data += text.data;
				node.removeChild(text);
				text = prev;
				text.data = text.data.replace(/[^\S]+/g, ' ');
				continue;
			}
		}

		if (child.nodeType === COMMENT_NODE) {
			child.remove();
			continue;
		}

		if (child.nodeType === ELEMENT_NODE) {
			if (previous?.nodeType === TEXT_NODE) {
				const prev = /** @type {Text} */ (previous);
				prev.data = prev.data.replace(/^[^\S]+$/, '\n');
			} else if (previous?.nodeType === ELEMENT_NODE) {
				node.insertBefore(document.createTextNode('\n'), child);
			}
			has_element_children = true;
			clean_children(/** @type {Element} */ (child), document);
		}

		previous = child;
	}

	if (node.firstChild && node.firstChild.nodeType === TEXT_NODE) {
		const text = /** @type {Text} */ (node.firstChild);
		text.data = text.data.trimStart();
	}

	if (node.lastChild && node.lastChild.nodeType === TEXT_NODE) {
		const text = /** @type {Text} */ (node.lastChild);
		text.data = text.data.trimEnd();
	}

	if (has_element_children && node.parentNode) {
		node.innerHTML = `\n  ${node.innerHTML.replace(/\n/g, '\n  ')}\n`;
	}

	if (template) {
		template.innerHTML = node.innerHTML;
	}
}

/**
 * @param {string} html
 * @returns {string}
 */
export function normalizeHtml(html) {
	const document = /** @type {Document} */ (globalThis.document);
	const node = document.createElement('div');
	node.innerHTML = html.replace(/\r\n/g, '\n').trim();
	clean_children(node, document);
	return node.innerHTML;
}

/**
 * @param {string} actual
 * @param {string} expected
 * @param {string} [message]
 */
export function htmlEqual(actual, expected, message) {
	try {
		const a = normalizeHtml(actual);
		const e = normalizeHtml(expected);
		if (message === undefined) assert.equal(a, e);
		else assert.equal(a, e, message);
	} catch (e) {
		if (Error.captureStackTrace) Error.captureStackTrace(/** @type {Error} */ (e), htmlEqual);
		throw e;
	}
}
