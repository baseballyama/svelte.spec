import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.lazy.recompute"],
	description: "After a dependency changes, an unconnected derived is re-evaluated only when it is next read",
	kind: 'runtime',
	test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['compute', 2, 'set', 'compute', 10, 10]);
	}
});
