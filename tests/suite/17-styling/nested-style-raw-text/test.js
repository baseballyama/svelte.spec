import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nested-style.raw-text"],
	description: "Braces in a nested style element are text",
	kind: 'runtime',
	html: "<div><style>p { color: {x}; }</style></div>",

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(target.querySelector('style').textContent, 'p { color: {x}; }');
	}
});
