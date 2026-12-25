import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.not'],
	description: 'The arguments of a :not(...) that is compared with no element of the component are kept',
	kind: 'runtime',
	warnings: [],

	test({ target, assert, window }) {
		const [a, b] = [...target.querySelectorAll('span')].map((e) => window.getComputedStyle(e).color);
		assert.notEqual(a, 'rgb(255, 0, 0)');
		assert.equal(b, 'rgb(255, 0, 0)');
	}
});
