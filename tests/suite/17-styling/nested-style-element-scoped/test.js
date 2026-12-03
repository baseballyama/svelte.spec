import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nested-style.element"],
	description: "A nested style element can be matched by the component style sheet, which then applies to it as to a scoped element: not to the nested style element of a child component, nor to a style element outside the component",
	kind: 'runtime',

	test({ target, assert, window, document }) {
		const display = (/** @type {Element} */ el) => window.getComputedStyle(el).display;
		const [own, child] = target.querySelectorAll('style');
		assert.equal(own.textContent, '.unused-by-anything {}');
		assert.equal(display(own), 'block');
		assert.equal(child.textContent, '.child-rule {}');
		assert.notEqual(display(child), 'block');
		const outside = document.createElement('style');
		document.body.append(outside);
		try {
			assert.notEqual(display(outside), 'block');
		} finally {
			outside.remove();
		}
	}
});
