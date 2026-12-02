import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.spread","css.scope.mark-stable"],
	description: "Class and attribute selectors apply to an element with a spread attribute, before and after the spread object changes (ported from the reference test css/spread)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const div = /** @type {Element} */ (target.querySelector('div'));
		assert.equal(cs(div).color, 'rgb(255, 0, 0)');
		/** @type {HTMLButtonElement} */ (target.querySelector('button')).click();
		flushSync();
		assert.notEqual(cs(div).color, 'rgb(255, 0, 0)');
		assert.equal(cs(div).fontWeight, '700');
		div.classList.add('foo');
		assert.equal(cs(div).color, 'rgb(255, 0, 0)');
	}
});
