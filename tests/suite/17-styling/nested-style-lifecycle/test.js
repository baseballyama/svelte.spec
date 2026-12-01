import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nested-style.lifecycle"],
	description: "A nested style element in an if block applies only while the block is rendered",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const p = target.querySelector('p');
		const button = target.querySelector('button');
		assert.equal(color(p), 'rgb(0, 0, 0)');
		button.click();
		flushSync();
		assert.equal(color(p), 'rgb(255, 0, 0)');
		button.click();
		flushSync();
		assert.equal(color(p), 'rgb(0, 0, 0)');
	}
});
