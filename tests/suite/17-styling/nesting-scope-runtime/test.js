import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nesting.scope","css.nesting.implicit"],
	description: "& refers to the scoped parent; a nested rule without & is a scoped descendant",
	kind: 'runtime',
	warnings: ["css_unused_selector"],

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const div = target.querySelector('div');
		assert.equal(window.getComputedStyle(target.querySelector('span')).fontWeight, '700');
		assert.notEqual(window.getComputedStyle(target.querySelector('.child')).fontWeight, '700');
		assert.equal(color(div), 'rgb(0, 0, 0)');
		target.querySelector('button').click();
		flushSync();
		assert.equal(color(div), 'rgb(255, 0, 0)');
	}
});
