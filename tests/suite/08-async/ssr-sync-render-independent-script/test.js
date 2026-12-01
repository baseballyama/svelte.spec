import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.sync-independent-step'],
	description: 'A script step that no template content depends on does not make a synchronous render() fail; the result is the rendered template, produced without waiting for the step',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	testServer({ assert, module, logs }) {
		const body = module.sync_body();
		assert.htmlEqual(body, '<p>static</p>');
		assert.deepEqual(logs, ['before']);
	}
});
