import { defineTest } from '#harness';

export default defineTest({
spec: ['source.trailing-whitespace'],
	description: 'Trailing U+00A0 and U+3000 are removed by preprocessing, while U+00A0 between elements is text',
	kind: 'runtime',

	test({ target, assert }) {
		const nodes = [...target.childNodes].filter((n) => n.nodeType !== 8 && !(n.nodeType === 3 && n.data === ''));
		assert.deepEqual(
			nodes.map((n) => (n.nodeType === 3 ? JSON.stringify(n.data) : n.nodeName)),
			['P', JSON.stringify('\u00A0'), 'P']
		);
	},

	testServer({ html, assert }) {
		assert.doesNotMatch(html.replace(/<!--[^]*?-->/g, ''), /[\u00A0\u3000]$/);
	}
});
