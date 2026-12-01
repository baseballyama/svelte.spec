import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.function-context-lost'],
	description: 'After an await inside an async function, the component context is gone: creating an effect there throws effect_orphan, while creating one before the await works (client only: effects do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'effect_orphan',

	async test({ assert, tick, logs }) {
		await tick();
		await tick();
		await new Promise((f) => setTimeout(f, 10));
		assert.deepEqual(logs, ['caught', 'effect created before await']);
	}
});
