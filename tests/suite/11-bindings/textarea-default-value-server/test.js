import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.textarea'],
	description: 'With a nullish bound value, the server renders the defaultValue of a textarea without children, which the client shows; with another value it renders that value (expected to fail in server mode on the reference, which renders an empty textarea)',
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.deepEqual([...target.querySelectorAll('textarea')].map((t) => t.value), ['fallback', 'given']);
	},
	testServer: ({ html, assert }) => {
		assert.ok(html.includes('<textarea>given</textarea>'));
		assert.ok(html.includes('<textarea>fallback</textarea>'));
	}
});
