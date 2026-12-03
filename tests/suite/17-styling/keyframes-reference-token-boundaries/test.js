import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.keyframes.unknown', 'css.keyframes.reference'],
	description: 'Only whole tokens equal to a local keyframes name are rewritten: fade-in, a-fade and fade-out, which contain the local name fade, are unchanged',
	kind: 'runtime',

	test({ target, assert, window }) {
		const cs = (/** @type {string} */ s) => window.getComputedStyle(/** @type {Element} */ (target.querySelector(s)));
		const scoped = cs('.c').animationName;
		assert.notEqual(scoped, 'fade');
		const names = cs('.a').animationName.split(',').map((s) => s.trim());
		assert.deepEqual(names, ['fade-in', 'a-fade', scoped]);
		assert.equal(cs('.b').animationName, 'fade-out');
	}
});
