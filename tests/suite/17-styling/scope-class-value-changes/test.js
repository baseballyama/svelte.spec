import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.mark-stable","css.scope.mark"],
	description: "An element keeps the scope while its class value goes through null, undefined, numbers, booleans, objects and strings (ported from the reference tests runtime-legacy/attribute-null-classname-with-style and attribute-null-func-classnames-with-style)",
	kind: 'runtime',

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
	}
});
