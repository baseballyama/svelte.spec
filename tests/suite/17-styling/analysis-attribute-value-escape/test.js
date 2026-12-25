import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute', 'css.analysis.escapes', 'css.analysis.attribute-value-escapes'],
	description: 'The value of an attribute selector is compared with its escapes replaced, in a quoted string and in an identifier (expected failure: the reference compares the text of the value as written, reports the selectors as unused and removes their rules)',
	kind: 'runtime',
	warnings: [],

	test({ target, assert, window }) {
		const colors = [...target.querySelectorAll('p, b, i')].map((el) => window.getComputedStyle(el).color);
		assert.deepEqual(colors, ['rgb(255, 0, 0)', 'rgb(255, 0, 0)', 'rgb(255, 0, 0)']);
	}
});
