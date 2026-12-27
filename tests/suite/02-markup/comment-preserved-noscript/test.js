import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.comment.preserved', 'options.preserve-comments', 'markup.element.noscript'],
	description: 'With preserveComments, a comment inside noscript is not created on the client, where noscript is empty, while a comment next to it is (client only: server rendering outputs the content)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { preserveComments: true },
	test: ({ target, assert }) => {
		const [outer, inner] = target.querySelectorAll('div, noscript');
		assert.deepEqual([...outer.childNodes].map((n) => n.nodeName), ['#comment', 'NOSCRIPT']);
		assert.equal(outer.firstChild.data, 'a');
		assert.equal(inner.childNodes.length, 0);
	}
});
