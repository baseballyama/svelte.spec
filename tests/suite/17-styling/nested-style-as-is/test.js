import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nested-style.as-is","css.nested-style.server"],
	description: "A nested style element is inserted as written and applies to the whole document",
	kind: 'runtime',
	html: "<div><style>p { color: red; }</style></div> <p class=\"child\">child</p>",

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.child')), 'rgb(255, 0, 0)');
	}
});
