import { defineTest } from '#harness';
import { probe, serverStyleTexts } from '../_lib/css.js';

export default defineTest({
	spec: ["css.injected.client","css.injected.server","css.injected.hydrate"],
	description: "With <svelte:options css=\"injected\" />, the component adds its style sheet to the head; server rendering puts it in the head; hydration does not duplicate it",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.equal(color(target.querySelector('p')), 'rgb(255, 0, 0)');
	},

	testServer({ html, head, assert }) {
		assert.equal((head.match(/<style\b/g) ?? []).length, 1);
		assert.equal(probe(globalThis.document, serverStyleTexts(head), html, 'p', 'color'), 'rgb(255, 0, 0)');
	}
});
