import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.nested.rerun","effect.teardown.order"],
	description: "When an effect re-runs, the effects it created are destroyed (their teardowns run first), then its own teardown runs, then its function",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [ba, bb] = target.querySelectorAll('button');
		bb.click();
		flushSync();
		ba.click();
		flushSync();
		assert.deepEqual(logs, [
			'outer 0',
			'inner 0 0',
			'inner teardown 0 0',
			'inner 0 1',
			'inner teardown 0 1',
			'outer teardown 0',
			'outer 1',
			'inner 1 1'
		]);
	}
});
