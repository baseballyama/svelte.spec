import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.per-component","css.injected.server","css.output.external"],
	description: "Only the component compiled with css=\"injected\" adds its style sheet; the CSS of the other component is external (ported from the reference test server-side-rendering/css-injected-options-nested)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		// the harness adds the external CSS of main.svelte; Nested adds its own
		assert.equal(document.head.querySelectorAll('style').length, 2);
		assert.equal(cs(/** @type {Element} */ (target.querySelector('.foo'))).color, 'rgb(255, 0, 0)');
		assert.equal(cs(/** @type {Element} */ (target.querySelector('.bar'))).color, 'rgb(255, 0, 0)');
	},

	testServer({ html, head, assert }) {
		assert.equal((head.match(/<style/g) ?? []).length, 1);
	}
});
