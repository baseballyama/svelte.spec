import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.has"],
	description: "A reaction that only evaluates 'b' in proxy re-runs when b is added or deleted, and not when another property is added (client only: effects do not run on the server)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [addB, addC, delB] = target.querySelectorAll('button');
		assert.deepEqual(logs, [false]);
		addC.click();
		flushSync();
		assert.deepEqual(logs, [false]);
		addB.click();
		flushSync();
		assert.deepEqual(logs, [false, true]);
		delB.click();
		flushSync();
		assert.deepEqual(logs, [false, true, false]);
	}
});
