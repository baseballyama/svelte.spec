import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.function-context-lost'],
	description: 'The effect_orphan error thrown by an effect created after an await of a function called by the script is a normal exception that the script can catch at its top-level await (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, tick, logs }) {
		await tick();
		assert.equal(logs.length, 1);
		assert.match(logs[0], /effect_orphan/);
	}
});
