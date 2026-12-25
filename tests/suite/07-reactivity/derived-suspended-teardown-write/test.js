import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.teardown-untracked', 'reactivity.derived.disconnect-owned-effects'],
	description: 'The run of a derived disconnects another derived, whose owned effect is suspended: a teardown runs outside any reaction, so it can write state (isolated: the check of writes depends on whether a legacy component has been loaded; client: effects do not run on the server)',
	kind: 'runtime',
	isolate: true,
	modes: ['client'],
	test({ module, assert, flushSync, logs }) {
		const stop = module.start();
		flushSync();
		assert.deepEqual(logs.splice(0), ['outer 0']);
		module.setA(1);
		flushSync();
		assert.deepEqual(logs.splice(0), ['outer 1']);
		assert.equal(module.getB(), 1);
		stop();
	}
});
