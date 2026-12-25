import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.keyframes.reference'],
	description: 'A comment next to a reference to a local keyframes name, or a comment with a semicolon before it, does not keep the reference from referring to the scoped keyframes name',
	kind: 'runtime',

	test({ target, assert, window }) {
		const names = (/** @type {string} */ s) =>
			window
				.getComputedStyle(/** @type {Element} */ (target.querySelector(s)))
				.animationName
				.replace(/\/\*.*?\*\//g, '')
				.split(',')
				.map((name) => name.trim());
		const [scoped] = names('.c');
		assert.notEqual(scoped, 'fade');
		assert.deepEqual(names('.a'), [scoped]);
		assert.deepEqual(names('.b'), [scoped]);
	}
});
