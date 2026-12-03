import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute"],
	description: "Attribute selectors whose value contains quotes apply to elements whose attribute has that value (expected failure: the reference strips quote characters from the value a second time, reports some selectors as unused and removes their rules)",
	kind: 'runtime',

	test({ target, assert, window }) {
		const colors = [...target.querySelectorAll('span')].map((el) => window.getComputedStyle(el).color);
		assert.deepEqual(colors, ['rgb(255, 0, 0)', 'rgb(255, 0, 0)', 'rgb(255, 0, 0)', 'rgb(255, 0, 0)']);
	}
});
