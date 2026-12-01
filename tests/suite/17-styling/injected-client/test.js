import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.client","css.injected.server","css.injected.hydrate"],
	description: "With <svelte:options css=\"injected\" />, the component adds its style sheet to the head; server rendering puts it in the head; hydration does not duplicate it",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.equal(color(target.querySelector('p')), 'rgb(255, 0, 0)');
	},

	testServer({ head, assert }) {
		assert.equal((head.match(/<style/g) ?? []).length, 1);
	}
});
