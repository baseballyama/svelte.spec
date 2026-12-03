import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.termination', 'batch.depth-exceeded'],
	description: 'An effect that invalidates itself in every run ends the flush with an error also when each run calls flushSync(): the rounds of the nested flushes do not restart the count. The test first measures how many runs the round limit allows without nested flushes, and stops the nested variant after twice that many runs (expected failure: the reference resets the count at the end of every nested flush and never stops). Client only: the measurement needs a fresh effect, which hydration would create the same way, so a second mode adds nothing',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, instance }) {
		const measured = instance.phase1();
		assert.ok(measured >= 1000, 'the round limit allows at least 1000 runs');
		const error = instance.phase2();
		assert.ok(error !== null, 'the flush throws');
		assert.notEqual(error.message, 'runaway');
	}
});
