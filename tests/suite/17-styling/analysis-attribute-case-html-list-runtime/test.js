import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute-case'],
	description: 'Attribute values are compared case-insensitively exactly for the attributes listed by the HTML Standard: lang and hreflang are, role is not (expected failure: the reference uses another list, so it removes the lang and hreflang rules, which apply in a browser, and keeps the role rule without a warning)',
	kind: 'runtime',

	test({ target, assert, window }) {
		const colors = [...target.querySelectorAll('p, a, span')].map((el) => window.getComputedStyle(el).color);
		assert.deepEqual(colors, ['rgb(255, 0, 0)', 'rgb(255, 0, 0)', 'rgb(0, 0, 0)']);
	}
});
