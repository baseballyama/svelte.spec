import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.class-dynamic', 'css.scope.own-elements'],
	description: 'A rule applies to a class that is separated from the text before it by an expression whose value is white space',
	kind: 'runtime',

	test({ target, assert, window }) {
		const p = /** @type {Element} */ (target.querySelector('p'));
		assert.deepEqual([...p.classList].filter((c) => c === 'a' || c === 'c'), ['a', 'c']);
		const style = window.getComputedStyle(p);
		assert.equal(style.backgroundColor, 'rgb(255, 0, 0)');
		assert.equal(style.color, 'rgb(255, 0, 0)');
	}
});
