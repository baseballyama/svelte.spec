import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.nan', 'reactivity.equality.strict'],
	description: 'A derived re-evaluated from NaN to NaN has changed (NaN !== NaN), so the effects that read it re-run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['effect NaN']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['effect NaN', 'effect NaN']);
	}
});
