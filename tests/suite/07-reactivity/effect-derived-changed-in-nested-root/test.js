import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates'],
	description: "An effect runs again if an effect root that its first run creates changes a source of a derived that the run has read (expected failure: the reference does not run it again)",
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ target, assert, flushSync, logs }) {
		flushSync();
		assert.deepEqual(logs, [0, 2]);
	}
});
