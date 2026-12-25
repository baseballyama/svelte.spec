import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.keyframes.reference'],
	description: 'A reference to a local keyframes name that is followed by !important without white space refers to the scoped keyframes name',
	kind: 'runtime',

	test({ target, assert, window }) {
		const names = (/** @type {string} */ s) =>
			window
				.getComputedStyle(/** @type {Element} */ (target.querySelector(s)))
				.animationName.split(',')
				.map((name) => name.trim());
		const [scoped] = names('.c');
		assert.notEqual(scoped, 'fade');
		assert.deepEqual(names('.a'), [scoped]);
		assert.deepEqual(names('.b'), ['other', scoped]);
	}
});
