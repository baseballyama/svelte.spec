import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.once","css.injected.server"],
	description: "Several instances add the style sheet once, on the client and on the server",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(document.head.querySelectorAll('style').length, 1);
		for (const p of target.querySelectorAll('p')) assert.equal(color(p), 'rgb(255, 0, 0)');
	},

	testServer({ head, assert }) {
		assert.equal((head.match(/<style/g) ?? []).length, 1);
	}
});
