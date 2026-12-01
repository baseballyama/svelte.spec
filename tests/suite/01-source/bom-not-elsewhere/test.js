import { defineTest } from '#harness';

export default defineTest({
spec: ['source.bom.not-elsewhere'],
	description: 'A U+FEFF that is not the first code point is character data',
	kind: 'runtime',

	test({ target, assert }) {
		assert.equal(target.querySelector('p').textContent, 'a\uFEFFb');
	},

	testServer({ html, assert }) {
		assert.ok(html.includes('a\uFEFFb'));
	}
});
