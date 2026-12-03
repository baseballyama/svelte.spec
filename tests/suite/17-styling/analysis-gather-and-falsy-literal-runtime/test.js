import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute-values-falsy'],
	description: 'A falsy literal on the left of && is a possible value of the attribute (expected failure: the reference compares the stringified literal, which is truthy, so it reports the selectors as unused and removes their rules)',
	kind: 'runtime',

	test({ target, assert, window }) {
		const [a, b] = target.querySelectorAll('p');
		assert.equal(a.getAttribute('title'), '0');
		assert.equal(b.getAttribute('title'), 'false');
		assert.equal(window.getComputedStyle(a).color, 'rgb(255, 0, 0)');
		assert.equal(window.getComputedStyle(b).backgroundColor, 'rgb(255, 0, 0)');
	}
});
