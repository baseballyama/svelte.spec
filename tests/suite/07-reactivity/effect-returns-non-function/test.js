import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.non-function-return'],
	description: 'A value returned by an effect function that is not callable is ignored: no error when the effect re-runs or is destroyed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [n, hide] = target.querySelectorAll('button');
		n.click();
		flushSync();
		hide.click();
		flushSync();
		assert.deepEqual(logs, ['run 0', 'run 1']);
	}
});
