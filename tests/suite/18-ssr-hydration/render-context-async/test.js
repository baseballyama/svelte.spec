import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.context', 'api.render.context-copy'],
	description: 'In an awaited render, the context option is visible to the root instance and to a child rendered after an await, and setContext in the root instance does not modify the given Map',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		const { body, keys } = await module.run();
		assert.htmlEqual(body, '<p>G 1</p> <span>G later</span>');
		assert.deepEqual(keys, ['given']);
	}
});
