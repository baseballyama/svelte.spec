import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.root"],
	description: ":root:has(...) gains no specificity from scoping",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(window.getComputedStyle(document.documentElement).getPropertyValue('--flag').trim(), 'global');
	}
});
