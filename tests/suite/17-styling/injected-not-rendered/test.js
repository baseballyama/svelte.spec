import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.server", "css.injected.client"],
	description: "An injected component that is imported but not rendered adds no style sheet, on the server or on the client, until it is first rendered",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		assert.equal(document.head.querySelectorAll('style').length, 0);
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('p'))).color, 'rgb(255, 0, 0)');
	},

	testServer({ head, assert }) {
		assert.equal((head.match(/<style\b/g) ?? []).length, 0);
	}
});
