import { defineTest } from '#harness';

export default defineTest({
spec: ['source.bom.leading', 'source.ts.lang-attribute'],
	description: 'A leading U+FEFF before the instance script is removed; the script and [TS] are unaffected',
	kind: 'runtime',
	html: '<p>1</p>',

	test({ target, assert }) {
		assert.ok(!target.textContent.includes('\uFEFF'));
	},

	testServer({ html, assert }) {
		assert.ok(!html.includes('\uFEFF'));
	}
});
