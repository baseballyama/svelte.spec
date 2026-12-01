import { defineTest } from '#harness';

export default defineTest({
spec: ['source.bom.leading'],
	description: 'A leading U+FEFF is not part of the template',
	kind: 'runtime',
	html: '<p>a</p>',

	test({ target, assert }) {
		assert.ok(!target.textContent.includes('\uFEFF'));
		const nodes = [...target.childNodes].filter((n) => n.nodeType !== 8 && !(n.nodeType === 3 && n.data === ''));
		assert.equal(nodes.length, 1);
		assert.equal(nodes[0].nodeName, 'P');
	},

	testServer({ html, assert }) {
		assert.ok(!html.includes('\uFEFF'));
	}
});
