import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation', 'reactivity.inv.no-lost-updates'],
	description: 'An effect that reads a derived, writes a source of the derived, and reads the derived again runs again: the version of the derived differs from the one its first read in the run saw, although the run saw the new value in its second read (expected failure: the reference compares with the versions at the end of the run). Client only: hydration creates the same effects as a mount, so a hydrate run repeats the scenario, and the expected-failure entry is recorded for the client mode',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['0 2', '2 2']);
	}
});
