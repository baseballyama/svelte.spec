import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.strict'],
	description: 'Equality is ===: null and undefined differ, the string "1" and the number 1 differ, and writing the same primitive again is not a change',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [undef, str, num, bool] = target.querySelectorAll('button');
		for (const b of [undef, undef, str, str, num, num, bool, bool]) {
			b.click();
			flushSync();
		}
		assert.deepEqual(logs, [
			'effect object null',
			'effect undefined undefined',
			'effect string 1',
			'effect number 1',
			'effect boolean true'
		]);
	}
});
