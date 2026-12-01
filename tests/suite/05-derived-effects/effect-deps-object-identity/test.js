import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.deps.granularity"],
	description: "An effect that only reads a reference to a $state object does not re-run when a property of the object changes",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['reference', 'property', 'derived', 'property', 'derived']);
	}
});
