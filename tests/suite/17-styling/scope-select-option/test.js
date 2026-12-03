import { defineTest } from '#harness';
import { withServerStyles } from '../_lib/css.js';

export default defineTest({
	spec: ["css.scope.own-elements"],
	description: "select and option elements with a value bear the scope, also when server-rendered and hydrated (ported from the reference tests server-side-rendering/option-scoped-class and select-value-scoped-class)",
	kind: 'runtime',
	// injected, so that the server mode can apply the style sheet of the head to the body
	compileOptions: { css: 'injected' },

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		for (const o of target.querySelectorAll('option')) assert.equal(cs(o).color, 'rgb(255, 0, 0)');
		for (const s of target.querySelectorAll('select')) assert.equal(cs(s).backgroundColor, 'rgb(255, 0, 0)');
	},

	testServer({ html, head, assert }) {
		withServerStyles(globalThis.document, head, html, (root, cs) => {
			assert.equal(root.querySelectorAll('option').length, 2);
			for (const o of root.querySelectorAll('option')) assert.equal(cs(o).color, 'rgb(255, 0, 0)');
			for (const s of root.querySelectorAll('select')) assert.equal(cs(s).backgroundColor, 'rgb(255, 0, 0)');
		});
	}
});
