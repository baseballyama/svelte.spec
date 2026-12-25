import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.no-dependencies', 'reactivity.inv.no-spurious-reruns'],
	description: 'A write that a child effect makes, while its parent runs, to a signal that only the previous run of the parent read does not run the parent again (expected failure: the reference runs it again)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run 1', 'run 2']);
	}
});
