import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nested-style.as-is","css.nested-style.server"],
	description: "A style element written as svelte:element in svelte:head holds the text of its expression, which is not scoped and is updated (ported from the reference test hydration/svelte-head-dynamic-style)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const p = /** @type {Element} */ (target.querySelector('p'));
		assert.equal(window.getComputedStyle(p).color, 'rgb(255, 0, 0)');
		/** @type {HTMLButtonElement} */ (target.querySelector('button')).click();
		flushSync();
		assert.equal(window.getComputedStyle(p).color, 'rgb(0, 0, 255)');
	},

	testServer({ html, head, assert }) {
		assert.ok(head.includes('.c { color: red; }'));
	}
});
