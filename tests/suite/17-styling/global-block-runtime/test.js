import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.block"],
	description: "The rules of a lone :global block are global",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const child = target.querySelector('.child');
		assert.equal(color(child), 'rgb(255, 0, 0)');
		assert.equal(window.getComputedStyle(child).fontWeight, '700');
	}
});
