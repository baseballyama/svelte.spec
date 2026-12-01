import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.thenable', 'api.render.sync-mode-await', 'api.render.hashes', 'api.render.html-alias'],
	description: 'Awaiting a render result of a component without asynchronous work yields the same head and body as a synchronous read, an empty hashes.script list, and a synchronously read html equal to body. (The html property of the awaited object outside async mode is not asserted: the async mode of the runtime is global to the process, and the harness shares a process between tests.)',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert }) {
		const { sync, awaited } = await module.run();
		assert.equal(awaited.head, sync.head);
		assert.equal(awaited.body, sync.body);
		assert.equal(sync.html, sync.body);
		assert.ok(Array.isArray(awaited.hashes.script));
		assert.equal(awaited.hashes.script.length, 0);
	}
});
