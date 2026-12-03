import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.applies', 'batch.flushsync.nested', 'batch.cascade'],
	description: 'The effects that a pre effect invalidates during a flush whose user effect calls flushSync() are run by that flush (expected failure: the reference drops them). Client only: hydration creates the same effects as a mount, so a hydrate run repeats the scenario, and the expected-failure entry is recorded for the client mode',
	kind: 'runtime',
	isolate: true,
	modes: ['client'],
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '3');
	}
});
