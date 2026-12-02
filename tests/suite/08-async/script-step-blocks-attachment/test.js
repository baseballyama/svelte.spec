import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.suspend'],
	description: 'Attachments on an element and on a component whose expressions read a binding declared after a top-level await run only after the script step has run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs, window }) {
		await new Promise((r) => setTimeout(r, 5));
		await tick();
		assert.deepEqual(logs, ['ready', 'ready']);
	}
});
