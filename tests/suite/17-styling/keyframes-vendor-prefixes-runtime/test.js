import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.keyframes.vendor', 'css.keyframes.reference'],
	description: 'Keyframes at-rules with the -moz-, -o- and -ms- prefixes define local keyframes names: a reference whose only definition is such an at-rule is rewritten, a reference to an undefined name is not',
	kind: 'runtime',

	test({ target, assert, window }) {
		const anim = (/** @type {string} */ s) => window.getComputedStyle(/** @type {Element} */ (target.querySelector(s))).animationName;
		assert.notEqual(anim('.moz'), 'm');
		assert.notEqual(anim('.o'), 'o');
		assert.notEqual(anim('.ms'), 'ms');
		assert.equal(anim('.none'), 'none-defined');
		// three different local names get three different scoped names
		assert.equal(new Set([anim('.moz'), anim('.o'), anim('.ms')]).size, 3);
	}
});
