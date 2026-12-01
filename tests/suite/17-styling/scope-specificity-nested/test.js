import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.specificity-nested","css.nesting.implicit"],
	description: "A nested rule under a rule with local selectors gains no extra specificity",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('p')), 'rgb(0, 128, 0)');
	}
});
