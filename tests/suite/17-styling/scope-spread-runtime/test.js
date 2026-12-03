import { defineTest } from '#harness';
import { withServerStyles } from '../_lib/css.js';

export default defineTest({
	spec: ["css.analysis.spread","css.scope.mark-stable"],
	description: "Class and attribute selectors apply to an element with a spread attribute, before and after the spread object changes (ported from the reference test css/spread)",
	kind: 'runtime',
	// injected, so that the server mode can apply the style sheet of the head to the body
	compileOptions: { css: 'injected' },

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
	},

	testServer({ html, head, assert }) {
		withServerStyles(globalThis.document, head, html, (root, cs) => {
			const div = /** @type {Element} */ (root.querySelector('div'));
			assert.equal(cs(div).color, 'rgb(255, 0, 0)');
			div.setAttribute('title', 'x');
			assert.equal(cs(div).fontWeight, '700');
		});
	}
});
