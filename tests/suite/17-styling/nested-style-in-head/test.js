import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nested-style.server","css.nested-style.as-is"],
	description: "A style element in svelte:head is rendered in the head, unchanged",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('p')), 'rgb(255, 0, 0)');
	},

	testServer({ head, assert }) {
		assert.ok(head.includes('<style>.h { color: red; }</style>'));
	}
});
