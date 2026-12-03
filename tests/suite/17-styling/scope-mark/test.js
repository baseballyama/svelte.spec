import { defineTest } from '#harness';
import { withServerStyles } from '../_lib/css.js';

export default defineTest({
	spec: ["css.scope.mark"],
	description: "Only elements that some selector might match bear the scope; classes added later only take effect on those elements",
	kind: 'runtime',
	// injected, so that the server mode can apply the style sheet of the head to the body
	compileOptions: { css: 'injected' },

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const span = target.querySelector('span');
		const b = target.querySelector('b');
		assert.equal(color(target.querySelector('i')), 'rgb(255, 0, 0)');
		span.classList.add('x');
		b.classList.add('x');
		assert.equal(color(span), 'rgb(255, 0, 0)');
		assert.equal(color(b), 'rgb(0, 0, 0)');
	},

	testServer({ html, head, assert }) {
		withServerStyles(globalThis.document, head, html, (root, cs) => {
			const span = /** @type {Element} */ (root.querySelector('span'));
			const b = /** @type {Element} */ (root.querySelector('b'));
			assert.equal(cs(/** @type {Element} */ (root.querySelector('i'))).color, 'rgb(255, 0, 0)');
			span.classList.add('x');
			b.classList.add('x');
			assert.equal(cs(span).color, 'rgb(255, 0, 0)');
			assert.equal(cs(b).color, 'rgb(0, 0, 0)');
		});
	}
});
