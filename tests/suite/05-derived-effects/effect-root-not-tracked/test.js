import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root.untracked"],
	description: "The function passed to $effect.root does not track dependencies and is not re-run",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['root 0']);
	}
});
