import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.spread'],
	description: 'An id or attribute selector might match an element whose spread attribute follows an attribute of the same name (expected failure: the reference stops at the static attribute before it reaches the spread, reports the selectors as unused and removes their rules)',
	kind: 'runtime',

	test({ target, assert, window }) {
		const p = /** @type {Element} */ (target.querySelector('p'));
		assert.equal(p.id, 'x');
		assert.equal(window.getComputedStyle(p).color, 'rgb(255, 0, 0)');
		assert.equal(window.getComputedStyle(p).backgroundColor, 'rgb(255, 0, 0)');
	}
});
