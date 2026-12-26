import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.keyframes.unknown'],
	description: 'A local keyframes name inside a string is not a reference',
	kind: 'runtime',

	test({ target, assert, window }) {
		assert.equal(window.getComputedStyle(target.querySelector('p')).animationName, '"a fade b"');
	}
});
