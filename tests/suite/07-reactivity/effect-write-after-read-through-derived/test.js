import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates', 'reactivity.set.self-invalidation'],
	description: 'An effect that writes a source after reading it runs again, also when the write first reaches it through a derived that its previous run read (expected failure: the reference marks it maybe-dirty, skips the self-invalidation and records the version of the end of the run). Client only: hydration creates the same effects as a mount, so a hydrate run repeats the scenario, and the expected-failure entry is recorded for the client mode',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['d 0']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['d 0', 's 0', 's 1']);
	}
});
