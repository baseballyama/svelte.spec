import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute","css.scope.only-own-elements"],
	description: "An attribute selector whose value begins with a space applies to the elements of the component only (ported from the reference tests runtime-legacy/css-space-in-attribute and runtime-legacy/css)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const [control, test] = target.querySelectorAll('p');
		assert.notEqual(cs(control).color, 'rgb(255, 0, 0)');
		assert.notEqual(cs(control).backgroundColor, 'rgb(0, 0, 0)');
		assert.equal(cs(test).color, 'rgb(255, 0, 0)');
		assert.equal(cs(test).backgroundColor, 'rgb(0, 0, 0)');
	}
});
