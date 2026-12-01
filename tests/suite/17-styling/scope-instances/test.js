import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements"],
	description: "All instances of a component are styled",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const ps = target.querySelectorAll('p');
		assert.equal(ps.length, 2);
		for (const p of ps) assert.equal(color(p), 'rgb(255, 0, 0)');
	}
});
