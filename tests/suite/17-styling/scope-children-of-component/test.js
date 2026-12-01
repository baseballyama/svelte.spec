import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements"],
	description: "Elements passed as children to another component are elements of the component that declares them",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.passed')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.wrapper')), 'rgb(0, 0, 0)');
	}
});
