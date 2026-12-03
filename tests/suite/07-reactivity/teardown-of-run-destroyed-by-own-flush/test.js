import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.teardown-once', 'reactivity.effect.teardown-on-destroy'],
	description: 'The teardown returned by a run of an effect that a flushSync() in the run destroyed is called when the run returns (expected failure: the reference never calls it). Client only: hydration creates the same effects as a mount, so a hydrate run repeats the scenario, and the expected-failure entry is recorded for the client mode',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['parent 0', 'child run', 'parent 1', 'child run', 'child teardown']);
	}
});
