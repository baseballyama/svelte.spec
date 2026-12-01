import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.thenable', 'api.render.sync-mode-await', 'api.render.hashes'],
	description: 'Awaiting a render result of a component without asynchronous work yields the same head and body as a synchronous read, and an empty hashes.script list',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert }) {
		const { sync, awaited } = await module.run();
		assert.equal(awaited.head, sync.head);
		assert.equal(awaited.body, sync.body);
		assert.ok(Array.isArray(awaited.hashes.script));
		assert.equal(awaited.hashes.script.length, 0);
	}
});
