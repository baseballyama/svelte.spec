import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.tracks', 'batch.flushsync.nested'],
	description: 'A signal that an effect reads after it called flushSync() is a dependency of the effect, also when that flush ran the effect again (expected failure: the reference loses the dependency). Client only: hydration creates the same effects as a mount, so a hydrate run repeats the scenario, and the expected-failure entry is recorded for the client mode',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		const [t, s] = target.querySelectorAll('button');
		t.click();
		flushSync();
		logs.length = 0;
		s.click();
		flushSync();
		assert.deepEqual(logs, ['read 5']);
	}
});
