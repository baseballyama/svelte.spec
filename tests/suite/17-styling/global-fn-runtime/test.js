import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.fn"],
	description: "div :global(strong) matches strong elements of any component inside a div of the component",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const [a, b] = target.querySelectorAll('strong');
		assert.equal(color(a), 'rgb(255, 0, 0)');
		assert.equal(color(b), 'rgb(0, 0, 0)');
	}
});
