import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.client"],
	description: "The css: \"injected\" compile option injects the style sheet",
	kind: 'runtime',
	compileOptions: { css: 'injected' },

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.equal(color(target.querySelector('p')), 'rgb(255, 0, 0)');
	},

	testServer({ head, assert }) {
		assert.equal((head.match(/<style/g) ?? []).length, 1);
	}
});
