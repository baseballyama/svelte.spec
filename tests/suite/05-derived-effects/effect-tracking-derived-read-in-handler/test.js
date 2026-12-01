import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.tracking"],
	description: "$effect.tracking() is true during the evaluation of a derived, even when the derived is read by an event handler",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [true]);
	}
});
