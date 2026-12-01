import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.whitespace.removable"],
	description: "White-space-only text between children of select, table parts, datalist and SVG elements is removed",
	kind: "runtime",
	test: ({ target, assert }) => {
		const texts = (el) => [...el.childNodes].filter((n) => n.nodeType === 3).length;
		assert.equal(texts(target.querySelector('select')), 0);
		assert.equal(texts(target.querySelector('tr')), 0);
		assert.equal(texts(target.querySelector('tbody')), 0);
		assert.equal(texts(target.querySelector('g')), 0);
		assert.equal(texts(target.querySelector('datalist')), 0);
		assert.equal(texts(target.querySelector('colgroup')), 0);
	}
});
