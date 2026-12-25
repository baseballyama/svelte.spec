import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-spurious-reruns', 'reactivity.effect.teardown-own-writes'],
	description: 'A write that the teardown of a child effect makes to a dependency of its parent, a pre effect that destroys the child because it runs again, is seen by that run and does not cause another one (expected failure: the reference runs the parent twice). Isolated: once a legacy component was loaded, teardowns run while the runes flag is false and the reference does not mark the effect',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run 3', 'child', 'child teardown', 'run 0', 'child']);
	}
});
