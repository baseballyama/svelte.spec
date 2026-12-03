import { defineTest } from '#harness';
import { withServerStyles } from '../_lib/css.js';

export default defineTest({
	spec: ["css.scope.mark-stable","css.scope.mark"],
	description: "An element keeps the scope while its class value goes through null, undefined, numbers, booleans, objects and strings (ported from the reference tests runtime-legacy/attribute-null-classname-with-style and attribute-null-func-classnames-with-style)",
	kind: 'runtime',
	// injected, so that the server mode can apply the style sheet of the head to the body
	compileOptions: { css: 'injected' },

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const div = /** @type {Element} */ (target.querySelector('div'));
		const button = /** @type {HTMLButtonElement} */ (target.querySelector('button'));
		assert.equal(window.getComputedStyle(div).color, 'rgb(128, 0, 128)');
		for (let i = 0; i < 9; i++) {
			button.click();
			flushSync();
			assert.equal(window.getComputedStyle(div).color, 'rgb(128, 0, 128)', String(i));
		}
		assert.ok(div.classList.contains('name'));
	},

	testServer({ html, head, assert }) {
		withServerStyles(globalThis.document, head, html, (root, cs) => {
			assert.equal(cs(/** @type {Element} */ (root.querySelector('div'))).color, 'rgb(128, 0, 128)');
		});
	}
});
