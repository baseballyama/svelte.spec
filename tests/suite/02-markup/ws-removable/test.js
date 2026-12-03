import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.removable'],
	description: 'White-space-only text between children of select, datalist, table, tbody, thead, tfoot, tr, colgroup and SVG elements is removed',
	kind: 'runtime',
	test: ({ target, assert }) => {
		/** @param {Element | null} el */
		const texts = (el) => [.../** @type {Element} */ (el).childNodes].filter((n) => n.nodeType === 3).length;
		for (const selector of ['select', '#body', '#body tbody', '#body tr', 'thead', 'thead tr', 'tfoot', 'tfoot tr', '#cols', 'colgroup', 'datalist', 'svg', 'g']) {
			assert.equal(texts(target.querySelector(selector)), 0, selector);
		}
	}
});
