import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.block-nested"],
	description: "A bare :global at the start of a nested rule refers to the parent elements",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const div = target.querySelector('div');
		assert.equal(color(div), 'rgb(0, 0, 0)');
		assert.equal(window.getComputedStyle(target.querySelector('.child')).fontWeight, '700');
		target.querySelector('button').click();
		flushSync();
		assert.equal(color(div), 'rgb(255, 0, 0)');
	}
});
