import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.array.methods', 'state.equality.strict'],
	description: 'A mutating method that assigns -0 to an element that is 0 keeps 0 when the element is a signal, since the values are equal by ===; reactions do not re-run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['effect']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['effect', 'zero true', 'other 5']);
	}
});
