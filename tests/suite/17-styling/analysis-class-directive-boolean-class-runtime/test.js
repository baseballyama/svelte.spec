import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.class-directive', 'css.scope.own-elements'],
	description: 'The rule of a class: directive applies to an element that also has a class attribute without a value',
	kind: 'runtime',

	test({ target, assert, window }) {
		const p = /** @type {Element} */ (target.querySelector('p'));
		assert.ok(p.classList.contains('x'));
		assert.equal(window.getComputedStyle(p).color, 'rgb(255, 0, 0)');
	}
});
