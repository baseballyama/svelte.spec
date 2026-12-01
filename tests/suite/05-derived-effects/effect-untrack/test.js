import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.deps.untrack"],
	description: "Values read inside untrack are not dependencies of an effect",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [ba, bb] = target.querySelectorAll('button');
		bb.click();
		flushSync();
		ba.click();
		flushSync();
		assert.deepEqual(logs, [[0, 0], [1, 1]]);
	}
});
