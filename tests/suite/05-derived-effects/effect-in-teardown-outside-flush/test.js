import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.orphan", "effect.in-teardown"],
	description: "A teardown function that runs outside a flush (an effect root destroyed from an event handler) has no current effect: calling $effect there throws effect_orphan, not effect_in_teardown",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'effect_orphan',
	test({ assert, target, logs, flushSync }) {
		flushSync();
		try {
			target.querySelector('button').click();
		} finally {
			assert.deepEqual(logs, ['teardown']);
		}
	}
});
