import { defineTest } from '#harness';

export default defineTest({
spec: ['source.bom.leading', 'source.bom.not-elsewhere'],
	description: 'Only the first U+FEFF is removed; a second one is character data of the template',
	kind: 'runtime',

	test({ target, assert }) {
		assert.equal(target.textContent, '\uFEFFa');
	},

	testServer({ html, assert }) {
		assert.ok(html.includes('\uFEFF<p>a</p>'));
		assert.ok(!html.includes('\uFEFF\uFEFF'));
	}
});
