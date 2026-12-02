import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.specificity"],
	description: "A selector with one class beats a selector with four type selectors after scoping, as before (ported from the reference test css/preserve-specificity)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const [a, b] = target.querySelectorAll('span');
		assert.equal(cs(a).color, 'rgb(255, 0, 0)');
		assert.equal(cs(b).color, 'rgb(0, 128, 0)');
		assert.equal(cs(b).fontFamily, cs(a).fontFamily);
	}
});
