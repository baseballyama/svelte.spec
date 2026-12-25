import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.owned-effects', 'reactivity.derived.self-reference'],
	description: 'The re-evaluation of a derived destroys an effect that the derived owns, whose teardown reads the derived: in development mode the derived is already being evaluated, so the read throws (client: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	test({ module, assert, flushSync, logs }) {
		const stop = module.start();
		assert.equal(module.get(), 0);
		flushSync();
		module.set(1);
		assert.equal(module.get(), 1);
		assert.deepEqual(logs, ['teardown threw']);
		stop();
	}
});
