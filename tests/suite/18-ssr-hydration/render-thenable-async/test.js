import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.thenable', 'api.render.hashes'],
	description: 'In async mode, awaiting a render result yields head, body and an empty hashes.script list',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		const { result } = await module.run();
		assert.htmlEqual(result.body, '<h1>Hello world</h1>');
		assert.htmlEqual(result.head, '<meta name="description" content="world">');
		assert.ok(Array.isArray(result.hashes.script));
		assert.equal(result.hashes.script.length, 0);
	}
});
