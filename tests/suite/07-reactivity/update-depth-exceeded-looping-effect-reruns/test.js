import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-no-boundary-ends-flush', 'reactivity.inv.error-containment'],
	description:
		'An effect that was scheduled when a flush ended with effect_update_depth_exceeded runs again when one of its dependencies changes later (expected failure: the reference never schedules it again). Not in server mode: effects do not run on the server',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		flushSync();
		assert.deepEqual(logs, ['off']);

		button.click();
		assert.throws(() => flushSync());

		button.click();
		flushSync();
		assert.deepEqual(logs, ['off', 'off']);
	}
});
