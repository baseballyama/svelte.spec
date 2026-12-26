import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.global.root'],
	description: 'A compound selector with :root in the arguments of :not(...) does not receive the scope requirement',
	kind: 'runtime',

	test({ target, assert, window, document }) {
		const color = (/** @type {string} */ selector) => window.getComputedStyle(target.querySelector(selector)).color;
		assert.equal(color('.in'), 'rgb(0, 0, 255)');
		assert.equal(color('.out'), 'rgb(0, 0, 255)');
		document.documentElement.classList.add('dark');
		try {
			assert.equal(color('.in'), 'rgb(255, 0, 0)');
			assert.equal(color('.out'), 'rgb(0, 0, 255)');
		} finally {
			document.documentElement.classList.remove('dark');
		}
	}
});
