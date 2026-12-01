import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.mark"],
	description: "Only elements that some selector might match bear the scope; classes added later only take effect on those elements",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const span = target.querySelector('span');
		const b = target.querySelector('b');
		assert.equal(color(target.querySelector('i')), 'rgb(255, 0, 0)');
		span.classList.add('x');
		b.classList.add('x');
		assert.equal(color(span), 'rgb(255, 0, 0)');
		assert.equal(color(b), 'rgb(0, 0, 0)');
	}
});
