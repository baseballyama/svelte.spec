import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.client","css.injected.persist","css.injected.hydrate"],
	description: "A legacy-mode component compiled in dev mode with css=\"injected\" adds its style sheet once, keeps it while its elements come and go, and hydration does not duplicate it",
	kind: 'runtime',
	compileOptions: { dev: true },

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const button = /** @type {HTMLButtonElement} */ (target.querySelector('button'));
		assert.equal(document.head.querySelectorAll('style').length, 1);
		button.click();
		flushSync();
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('p'))).color, 'rgb(255, 0, 0)');
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('p'))).color, 'rgb(255, 0, 0)');
	},

	testServer({ html, head, assert }) {
		assert.equal((head.match(/<style/g) ?? []).length, 1);
	}
});
