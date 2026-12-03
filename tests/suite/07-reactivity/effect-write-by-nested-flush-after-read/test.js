import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates', 'batch.flushsync.nested'],
	description: 'A write that effects run by a flushSync() inside the first run of an effect make to a signal that the run read before the call runs the effect again (expected failure: the reference records the version of the end of the run and does not run it again). Client only: hydration creates the same effects as a mount, so a hydrate run repeats the scenario, and the expected-failure entry is recorded for the client mode',
	kind: 'runtime',
	isolate: true,
	modes: ['client'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.equal(logs.at(-2), 'reader 3');
		assert.equal(logs.at(-1), 'after 3');
	}
});
