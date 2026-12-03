import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.thenable', 'api.render.hashes', 'api.render.html-alias'],
	description: 'In async mode, awaiting a render result yields head, body and an empty hashes.script list, also with csp.hash when no inline script is added; the html property read synchronously equals body',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		const { result } = await module.run();
		assert.htmlEqual(result.body, '<h1>Hello world</h1>');
		assert.htmlEqual(result.head, '<meta name="description" content="world">');
		assert.ok(Array.isArray(result.hashes.script));
		assert.equal(result.hashes.script.length, 0);
		const sync = await module.run_sync_html();
		assert.equal(sync.html, sync.body);
		assert.htmlEqual(sync.body, '<p>plain</p>');
		const hashed = await module.run_hash();
		assert.deepEqual(hashed.hashes.script, []);
		assert.equal(hashed.head.replace(/<!--[\s\S]*?-->/g, '').trim(), '');
	}
});
