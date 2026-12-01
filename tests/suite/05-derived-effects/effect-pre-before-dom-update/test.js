import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.pre.timing"],
	description: "$effect.pre re-runs before the DOM of its component is updated, $effect after",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [
			['pre', 0, undefined],
			['effect', 0, '0'],
			['pre', 1, '0'],
			['effect', 1, '1']
		]);
	}
});
