import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.teardown-untracked', 'reactivity.derived.disconnect-owned-effects'],
	description: 'The run of a derived disconnects another derived, whose owned effect is suspended: the running derived does not depend on the source that the teardown of the effect reads (client: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, flushSync, logs }) {
		const stop = module.start();
		flushSync();
		assert.deepEqual(logs.splice(0), ['evaluate']);
		module.setA(1);
		flushSync();
		assert.deepEqual(logs.splice(0), ['evaluate', 'teardown 0']);
		module.setB(1);
		flushSync();
		assert.deepEqual(logs.splice(0), []);
		stop();
	}
});
