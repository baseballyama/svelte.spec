import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.teardown.values","effect.order.rounds"],
	description: "Each teardown of a flush sees the values that its effect saw in its last run, not values written by user effects earlier in the same round. Effects only run on the client (ported from runtime-runes/effect-teardown-seen-values)",
	kind: 'runtime',
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		assert.deepEqual(logs, ['before: x=0', 'after: x=0 z=0']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['before: x=0', 'after: x=0 z=0', 'x=1', 'z=1', 'before cleanup: x=0', 'before: x=1', 'after cleanup: x=0 z=0', 'after: x=1 z=1']);
	}
});
