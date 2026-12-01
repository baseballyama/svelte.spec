import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.scope.descendant"],
	description: "Sibling combinators apply between scoped elements",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const p = target.querySelector('p');
		assert.equal(color(p), 'rgb(255, 0, 0)');
		target.querySelector('button').click();
		flushSync();
		assert.equal(color(p), 'rgb(0, 0, 0)');
		assert.equal(window.getComputedStyle(p).fontWeight, '700');
	}
});
