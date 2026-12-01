import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.at-rules"],
	description: "Rules inside @media, @supports and @layer are scoped",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const own = target.querySelector('.own');
		const child = target.querySelector('.child');
		assert.equal(color(own), 'rgb(255, 0, 0)');
		assert.equal(window.getComputedStyle(own).backgroundColor, 'rgb(0, 0, 255)');
		assert.equal(window.getComputedStyle(own).fontWeight, '700');
		assert.equal(color(child), 'rgb(0, 0, 0)');
		assert.notEqual(window.getComputedStyle(child).fontWeight, '700');
	}
});
