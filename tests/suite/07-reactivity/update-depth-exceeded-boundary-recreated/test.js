import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.depth-exceeded', 'effect.update-depth', 'reactivity.inv.termination'],
	description: 'A flush in which an error boundary is created again in every round, and handles the error in every round, ends by throwing effect_update_depth_exceeded (the effect stops writing after 50000 runs, so that an implementation that does not end the flush fails instead of hanging)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		assert.throws(() => flushSync(), /effect_update_depth_exceeded/);
		assert.ok(!logs.includes('gave up'));
	}
});
