import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.escapes"],
	description: "Selectors with escapes are compared by their value, so their rules are kept and apply to the elements, including a class added by a class: directive at runtime",
	kind: 'runtime',

	test({ target, assert, window, flushSync }) {
		const ps = target.querySelectorAll('p');
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(ps[0]), 'rgb(255, 0, 0)');
		assert.equal(color(ps[1]), 'rgb(255, 0, 0)');
		assert.equal(color(ps[2]), 'rgb(255, 0, 0)');
		assert.equal(color(ps[3]), 'rgb(0, 0, 0)');
		assert.equal(color(ps[4]), 'rgb(255, 0, 0)');
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(color(ps[3]), 'rgb(255, 0, 0)');
	}
});
