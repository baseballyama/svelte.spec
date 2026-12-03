import { defineTest } from '#harness';
import { withServerStyles } from '../_lib/css.js';

export default defineTest({
	spec: ["css.scope.own-elements"],
	description: "A scoped rule applies to the elements of the component in blocks and in rendered snippets",
	kind: 'runtime',
	// injected, so that the server mode can apply the style sheet of the head to the body
	compileOptions: { css: 'injected' },

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		for (const p of target.querySelectorAll('p')) assert.equal(color(p), 'rgb(255, 0, 0)', p.className);
	},

	testServer({ html, head, assert }) {
		withServerStyles(globalThis.document, head, html, (root, cs) => {
			const ps = root.querySelectorAll('p');
			assert.equal(ps.length, 3);
			for (const p of ps) assert.equal(cs(p).color, 'rgb(255, 0, 0)', p.className);
		});
	}
});
