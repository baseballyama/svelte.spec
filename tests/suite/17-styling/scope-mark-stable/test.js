import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.mark-stable"],
	description: "Elements keep the scope when their class attribute changes",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const [p, span, em] = [target.querySelector('p'), target.querySelector('span'), target.querySelector('em')];
		for (const el of [p, span, em]) assert.equal(color(el), 'rgb(255, 0, 0)');
		target.querySelector('button').click();
		flushSync();
		for (const el of [p, span, em]) {
			assert.equal(color(el), 'rgb(255, 0, 0)');
			assert.equal(window.getComputedStyle(el).fontWeight, '700');
		}
	}
});
