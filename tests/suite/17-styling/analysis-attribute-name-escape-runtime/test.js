import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.escapes", "css.analysis.attribute"],
	description: "Attribute selectors with an escape in the name apply to an element with that attribute (expected failure: the reference keeps the backslash, reports the selector as unused and removes the rule)",
	kind: 'runtime',

	test({ target, assert, window }) {
		const color = (/** @type {string} */ sel) => window.getComputedStyle(/** @type {Element} */ (target.querySelector(sel))).color;
		assert.equal(color('.a'), 'rgb(255, 0, 0)');
		assert.equal(color('.b'), 'rgb(255, 0, 0)');
	}
});
