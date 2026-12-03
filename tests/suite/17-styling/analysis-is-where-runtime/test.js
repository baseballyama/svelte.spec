import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.is-where"],
	description: "A complex selector with :is(...) or :where(...) is kept when one argument might match; it applies through every argument at runtime, including one that matches only after a change",
	kind: 'runtime',

	test({ target, assert, window, flushSync }) {
		const cs = (/** @type {string} */ sel) => window.getComputedStyle(/** @type {Element} */ (target.querySelector(sel)));
		assert.equal(cs('.a').color, 'rgb(255, 0, 0)');
		assert.equal(cs('.a').fontWeight, '700');
		assert.equal(cs('.b').color, 'rgb(255, 0, 0)');
		assert.equal(cs('.c').color, 'rgb(0, 0, 0)');
		assert.notEqual(cs('.c').fontWeight, '700');
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(target.querySelector('.b')?.parentElement?.localName, 'section');
		assert.equal(cs('.b').color, 'rgb(255, 0, 0)');
		assert.equal(cs('.b').fontWeight, '700');
	}
});
