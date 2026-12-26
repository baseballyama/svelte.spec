import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.global.fn-compound'],
	description: 'In :global(.x):has(p), only the argument of :has(...) is scoped: an element of another component matches if it contains a p of the component',
	kind: 'runtime',

	test({ target, assert, window }) {
		const [own, outer, inner] = target.querySelectorAll('.x');
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(own), 'rgb(255, 0, 0)');
		assert.equal(color(outer), 'rgb(0, 0, 0)');
		assert.equal(color(inner), 'rgb(0, 0, 0)');
	}
});
