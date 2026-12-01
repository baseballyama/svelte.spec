import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.server'],
	description: 'Server rendering outputs nothing for svelte:body and does not evaluate its attributes',
	kind: 'runtime',
	modes: ['server'],
	ssrHtml: '<p>x</p>',
	testServer({ logs, assert, html }) {
		assert.deepEqual(logs, []);
		assert.equal(html.includes('body'), false);
	}
});
