import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values"],
	description: "When a teardown function runs because of a re-run, state and deriveds it reads have the values from before the writes that caused the re-run",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['up', false, false], ['down', false, false], ['up', true, true]]);
	}
});
