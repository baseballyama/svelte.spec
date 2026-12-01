import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.persist","css.injected.once"],
	description: "The injected style element stays when instances are destroyed and is not added again when they are recreated",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const button = target.querySelector('button');
		assert.equal(document.head.querySelectorAll('style').length, 1);
		button.click();
		flushSync();
		assert.equal(target.querySelector('p'), null);
		assert.equal(document.head.querySelectorAll('style').length, 1);
		button.click();
		flushSync();
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.equal(color(target.querySelector('p')), 'rgb(255, 0, 0)');
	}
});
