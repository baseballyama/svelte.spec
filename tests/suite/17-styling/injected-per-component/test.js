import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.per-component"],
	description: "Each injected component adds its own style sheet",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(document.head.querySelectorAll('style').length, 2);
		assert.equal(color(target.querySelector('.a')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.b')), 'rgb(0, 0, 255)');
	},

	testServer({ head, assert }) {
		assert.equal((head.match(/<style/g) ?? []).length, 2);
	}
});
