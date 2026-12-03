import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.thenable', 'api.render.sync-mode-await', 'api.render.hashes', 'api.render.html-alias'],
	description: 'Awaiting a render result of a component without asynchronous work yields the same head and body as a synchronous read, an empty hashes.script list, and a synchronously read html equal to body. The html property of the awaited object, when reading it does not throw, equals body (outside async mode it must not throw; the async mode of the runtime is global to the process, and the harness shares a process between tests, so the test cannot require that the read does not throw).',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert }) {
		const { sync, awaited } = await module.run();
		assert.equal(awaited.head, sync.head);
		assert.equal(awaited.body, sync.body);
		assert.equal(sync.html, sync.body);
		assert.ok(Array.isArray(awaited.hashes.script));
		assert.equal(awaited.hashes.script.length, 0);
		// Outside async mode the awaited object has html equal to body. Whether the runtime is in async
		// mode depends on the tests that ran before in the same worker process, which a test cannot
		// control; reading html throws only in async mode (api.render.html-deprecated), so a read that
		// does not throw must give body.
		let html;
		let threw = false;
		try {
			html = awaited.html;
		} catch {
			threw = true;
		}
		if (!threw) assert.equal(html, awaited.body);
	}
});
