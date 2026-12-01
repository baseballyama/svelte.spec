import { defineTest } from '#harness';

export default defineTest({
spec: ['options.preserve-comments'],
	description: 'With preserveComments, template comments are rendered',
	kind: 'runtime',
	compileOptions: { preserveComments: true },
	html: '<div><p>a</p></div>',

	test({ target, assert }) {
		const div = target.querySelector('div');
		const comments = [...div.childNodes].filter((n) => n.nodeType === 8 && n.data === ' kept ');
		assert.equal(comments.length, 1);
	},

	testServer({ html, assert }) {
		assert.ok(html.includes('<!-- kept -->'));
	}
});
