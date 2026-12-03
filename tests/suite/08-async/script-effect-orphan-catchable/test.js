import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.function-context-lost'],
	description: 'The effect_orphan error thrown by an effect created after an await of a function called by the script is a normal exception: the script can catch it at its top-level await and then continues with its later steps (client only: effects do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'effect_orphan',

	async test({ assert, target, tick, logs }) {
		await tick();
		await tick();
		await new Promise((f) => setTimeout(f, 10));
		assert.deepEqual(logs, ['caught']);
		assert.htmlEqual(target.innerHTML, '<p>script continued</p>');
	}
});
