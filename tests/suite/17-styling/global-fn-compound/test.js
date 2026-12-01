import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.fn-compound"],
	description: "p:global(.x) matches scoped p elements with class x, including a class added programmatically",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const own = target.querySelector('.own');
		const child = target.querySelector('.child');
		assert.equal(color(own), 'rgb(0, 0, 0)');
		own.classList.add('x');
		child.classList.add('x');
		assert.equal(color(own), 'rgb(255, 0, 0)');
		assert.equal(color(child), 'rgb(0, 0, 0)');
	}
});
