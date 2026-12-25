import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-spurious-reruns', 'reactivity.effect.teardown-own-writes'],
	description: 'A write that the teardown of a pre effect makes to a dependency of the effect, before the effect runs again, is seen by that run and does not cause another one (expected failure: the reference runs the effect twice). Isolated: once a legacy component was loaded, teardowns run while the runes flag is false and the reference does not mark the effect',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run 3 0', 'run 4 1']);
	}
});
