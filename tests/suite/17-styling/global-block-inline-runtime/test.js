import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.block-inline"],
	description: "X :global Y leaves Y unscoped, and X :global.y means X.y",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.child')), 'rgb(255, 0, 0)');
		const s = target.querySelector('.s');
		assert.equal(color(s), 'rgb(0, 0, 0)');
		s.classList.add('y');
		assert.equal(color(s), 'rgb(0, 0, 255)');
	}
});
