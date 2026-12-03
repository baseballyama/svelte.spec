import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.per-component"],
	description: "Two components with different filenames and identical style sheets have different scopes: the .x rule of A does not match an element of B that gets class x",
	kind: 'runtime',

	test({ target, assert, window }) {
		const weight = (/** @type {Element} */ el) => window.getComputedStyle(el).fontWeight;
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const [a, b] = target.querySelectorAll('p');
		assert.equal(weight(a), '700');
		assert.equal(color(a), 'rgb(255, 0, 0)');
		assert.equal(color(b), 'rgb(255, 0, 0)');
		assert.notEqual(weight(b), '700');
		b.classList.add('x');
		assert.notEqual(weight(b), '700');
	}
});
