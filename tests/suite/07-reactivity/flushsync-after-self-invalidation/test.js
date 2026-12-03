import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation', 'batch.flushsync.nested'],
	description: 'An effect that writes a source it read for the first time in the same run and then calls flushSync() runs again (expected failure: the reference throws an internal TypeError). Client only: hydration creates the same effects as a mount, so a hydrate run repeats the scenario, and the expected-failure entry is recorded for the client mode',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		const [go, hide] = target.querySelectorAll('button');
		go.click();
		try {
			flushSync();
			assert.deepEqual(logs.at(-1), 'run 1');
			assert.htmlEqual(target.querySelector('p').innerHTML, '1');
		} finally {
			// write the source of the first flush again, so that its batch completes even if that flush failed
			hide.click();
			try {
				flushSync();
			} catch {}
		}
	}
});
