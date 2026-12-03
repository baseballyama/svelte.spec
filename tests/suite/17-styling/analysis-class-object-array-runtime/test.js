import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-object-array"],
	description: "Rules for the keys of a class object and the possible values of class array elements are kept, so they apply when the classes are added at runtime",
	kind: 'runtime',

	test({ target, assert, window, flushSync }) {
		const [x, y] = target.querySelectorAll('p');
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		assert.equal(cs(x).color, 'rgb(0, 0, 0)');
		assert.notEqual(cs(y).fontWeight, '700');
		assert.equal(cs(y).fontStyle, 'italic');
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(cs(x).color, 'rgb(255, 0, 0)');
		assert.equal(cs(y).fontWeight, '700');
	}
});
