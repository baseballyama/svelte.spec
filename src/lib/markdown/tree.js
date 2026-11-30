// A tiny element tree used to build mdsvex nodes from plugin code.
//
// Plugins cannot inject raw HTML into an mdsvex 1.x document; they create nodes through the
// node view API. Renderers in this folder return `Tree` values and `mount` turns them into
// nodes. Text is always text: mdsvex escapes `<`, `&`, `{` and `}` in it, so code that
// contains Svelte syntax is safe.

/**
 * @typedef {string | { code: string } | { tag: string, attrs?: Record<string, string>, children?: Tree[] }} Tree
 */

/**
 * @param {string} tag
 * @param {Record<string, string | undefined | null | false>} [attrs]
 * @param {Tree[]} [children]
 * @returns {Tree}
 */
export function h(tag, attrs = {}, children = []) {
	/** @type {Record<string, string>} */
	const clean = {};
	for (const [k, v] of Object.entries(attrs)) {
		if (v !== undefined && v !== null && v !== false) clean[k] = String(v);
	}
	return { tag, attrs: clean, children };
}

/**
 * Appends trees as children of a node view.
 * @param {any} view   an mdsvex NodeView
 * @param {Tree[]} trees
 */
export function mount(view, trees) {
	for (const t of trees) {
		if (typeof t === 'string') {
			if (t !== '') view.append('text', t);
		} else if ('code' in t) {
			view.append('code_span', {}).append('text', t.code);
		} else {
			const el = view.append('html', { tag: t.tag, attributes: t.attrs ?? {} });
			mount(el, t.children ?? []);
		}
	}
}

/**
 * Turns an element view (e.g. a converted code fence) into the given element.
 * @param {any} view
 * @param {{ tag: string, attrs?: Record<string, string>, children?: Tree[] }} tree
 */
export function become(view, tree) {
	view.type = 'html';
	view.attrs.tag = tree.tag;
	view.attrs.attributes = tree.attrs ?? {};
	mount(view, tree.children ?? []);
}

/**
 * Plain text of a tree (for titles, aria labels).
 * @param {Tree[]} trees
 * @returns {string}
 */
export function text_of(trees) {
	return trees
		.map((t) => (typeof t === 'string' ? t : 'code' in t ? t.code : text_of(t.children ?? [])))
		.join('');
}
