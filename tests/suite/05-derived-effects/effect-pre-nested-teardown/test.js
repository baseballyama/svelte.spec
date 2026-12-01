import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.pre.like-effect"],
	description: "$effect.pre tracks dependencies and runs teardown functions like $effect",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['pre 0', 'teardown 0', 'pre 1']);
	}
});
