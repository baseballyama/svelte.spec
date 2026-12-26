import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.global.fn', 'css.global.block-inline'],
	description: 'Every :global(...) of a compound selector is replaced by its argument, also when all its simple selectors are global',
	kind: 'runtime',

	test({ target, assert, window }) {
		const color = (/** @type {string} */ selector) => window.getComputedStyle(target.querySelector(selector)).color;
		assert.equal(color('p'), 'rgb(255, 0, 0)');
		assert.equal(color('.both'), 'rgb(255, 0, 0)');
		assert.equal(color('.one'), 'rgb(0, 0, 0)');
		assert.equal(color('.c.d'), 'rgb(255, 0, 0)');
		target.querySelector('p').className += ' e f';
		target.querySelector('p').classList.remove('a');
		assert.equal(color('p'), 'rgb(255, 0, 0)');
	}
});
