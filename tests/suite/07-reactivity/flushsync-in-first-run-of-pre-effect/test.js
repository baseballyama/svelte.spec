import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates', 'batch.flushsync.nested'],
	description: 'An effect created by a pre effect that then calls flushSync() in its first run runs, although that flush cannot reach it (expected failure: the reference never runs it; sveltejs/svelte#18522). Client only: hydration creates the same effects as a mount, so a hydrate run repeats the scenario, and the expected-failure entry is recorded for the client mode',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['inner']);
	}
});
