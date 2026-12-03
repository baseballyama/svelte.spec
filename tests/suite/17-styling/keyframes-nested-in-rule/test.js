import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.keyframes.reference', 'css.keyframes.scoped'],
	description: 'A keyframes at-rule nested in a style rule defines a local keyframes name: a reference to it in another rule is rewritten',
	kind: 'runtime',

	test({ target, assert, window }) {
		const name = window.getComputedStyle(/** @type {Element} */ (target.querySelector('span'))).animationName;
		assert.notEqual(name, 'inner');
		assert.ok(name.length > 0);
	}
});
