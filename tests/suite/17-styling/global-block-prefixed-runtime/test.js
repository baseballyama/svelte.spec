import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.block-prefixed"],
	description: "The rules of X :global { ... } apply to any matching element inside the scoped X",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const [a, b] = target.querySelectorAll('.child');
		assert.equal(color(a), 'rgb(255, 0, 0)');
		assert.equal(color(b), 'rgb(0, 0, 0)');
	}
});
