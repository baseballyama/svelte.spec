import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.svg","css.custom-property.server"],
	description: "In SVG the wrapper is a g element",
	kind: 'runtime',
	html: "<svg><g style=\"--fill: red;\"><rect width=\"1\" height=\"1\"></rect></g></svg>",

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const g = target.querySelector('g');
		assert.equal(g.namespaceURI, 'http://www.w3.org/2000/svg');
		assert.equal(g.style.getPropertyValue('--fill'), 'red');
		assert.equal(g.style.display, '');
	}
});
