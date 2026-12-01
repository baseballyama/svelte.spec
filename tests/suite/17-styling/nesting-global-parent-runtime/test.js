import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.nesting-global-parent", "css.global.nested-rules"],
	description: "A nested & .bar rule inside :global(.foo), which matches no element of the component, applies to elements of other components",
	kind: 'runtime',

	test({ target, assert, window }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.bar')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.other')), 'rgb(0, 0, 0)');
	}
});
