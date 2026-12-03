import { defineTest } from '#harness';
import { withServerStyles } from '../_lib/css.js';

export default defineTest({
	spec: ["css.scope.mark-stable"],
	description: "Elements keep the scope when their class attribute changes",
	kind: 'runtime',
	// injected, so that the server mode can apply the style sheet of the head to the body
	compileOptions: { css: 'injected' },

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const [p, span, em] = [target.querySelector('p'), target.querySelector('span'), target.querySelector('em')];
		for (const el of [p, span, em]) assert.equal(color(el), 'rgb(255, 0, 0)');
		target.querySelector('button').click();
		flushSync();
		for (const el of [p, span, em]) {
			assert.equal(color(el), 'rgb(255, 0, 0)');
			assert.equal(window.getComputedStyle(el).fontWeight, '700');
		}
	},

	testServer({ html, head, assert }) {
		withServerStyles(globalThis.document, head, html, (root, cs) => {
			for (const sel of ['p', 'span', 'em']) {
				const el = /** @type {Element} */ (root.querySelector(sel));
				assert.equal(cs(el).color, 'rgb(255, 0, 0)', sel);
				el.classList.add('b');
				assert.equal(cs(el).fontWeight, '700', sel);
			}
		});
	}
});
