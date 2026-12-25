import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.server.textarea'],
	description: 'The bound value of a textarea takes precedence over children that contain an expression tag, on the client, on the server and after hydration (expected to fail in server and hydrate mode on the reference, which renders the children on the server and then assigns them to the bound value)',
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('textarea').value, 'bound');
		assert.equal(target.querySelector('output').textContent, 'bound');
	},
	testServer: ({ html, assert }) => {
		assert.ok(html.includes('<textarea>bound</textarea>'), html);
	}
});
