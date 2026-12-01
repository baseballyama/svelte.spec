import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.equality"],
	description: "A derived that evaluates to a new object is considered changed even if the object is structurally equal",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['object', true], ['boolean', true], ['object', true]]);
	}
});
