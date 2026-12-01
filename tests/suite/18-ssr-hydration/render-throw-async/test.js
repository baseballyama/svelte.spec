import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.throw'],
	description: 'In async mode, an exception thrown after an await in an instance script, or by a rejected await expression of the template, rejects the awaited render result',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert, logs }) {
		assert.deepEqual(await module.run(), ['late', 'tpl']);
		assert.deepEqual(logs, ['destroy']);
	}
});
