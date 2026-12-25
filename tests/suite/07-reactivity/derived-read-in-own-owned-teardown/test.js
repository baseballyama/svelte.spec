import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.owned-effects', 'reactivity.derived.self-reference'],
	description: 'The re-evaluation of a derived destroys an effect that the derived owns, whose teardown reads the derived: outside development mode the read computes the value that the teardown sees (client: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: false },
	test({ module, assert, flushSync, logs }) {
		const stop = module.start();
		assert.equal(module.get(), 0);
		flushSync();
		module.set(1);
		assert.equal(module.get(), 1);
		assert.deepEqual(logs, ['teardown 1']);
		stop();
	}
});
