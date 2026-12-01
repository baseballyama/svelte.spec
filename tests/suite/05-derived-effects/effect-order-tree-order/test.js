import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.order.siblings"],
	description: "Effects scheduled in the same flush run in the order of the effect tree (declaration order), not in the order their dependencies were written",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['a', 2], ['b', 2], ['c', 2]]);
	}
});
