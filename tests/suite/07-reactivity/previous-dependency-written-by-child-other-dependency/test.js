import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-spurious-reruns'],
	description: 'A write that a child effect makes, while its parent runs, to a signal that only the previous run of the parent read does not run the parent again when it reads another signal (expected failure: the reference runs it again)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [step, other] = target.querySelectorAll('button');
		step.click();
		flushSync();
		assert.deepEqual(logs, ['run 1', 'run 2']);

		other.click();
		flushSync();
		assert.deepEqual(logs, ['run 1', 'run 2', 'run 3']);
	}
});
