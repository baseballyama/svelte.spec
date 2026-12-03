import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.dedupe'],
	description: 'A derived that reads a source several times, read several times by an effect, is evaluated once and the effect runs once per change',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['evaluate', 'effect 0 0', 'evaluate', 'effect 3 3']);
	}
});
