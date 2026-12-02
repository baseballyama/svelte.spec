import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements"],
	description: "select and option elements with a value bear the scope, also when server-rendered and hydrated (ported from the reference tests server-side-rendering/option-scoped-class and select-value-scoped-class)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		for (const o of target.querySelectorAll('option')) assert.equal(cs(o).color, 'rgb(255, 0, 0)');
		for (const s of target.querySelectorAll('select')) assert.equal(cs(s).backgroundColor, 'rgb(255, 0, 0)');
	}
});
