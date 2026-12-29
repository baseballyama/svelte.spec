import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override'],
	description:
		'A logical assignment to a derived variable evaluates its right operand only when ECMAScript would, and assigns also when it short-circuits: the current value notifies nothing, except NaN, which is not equal to itself',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, flushSync, logs }) {
		const run = (i) => {
			logs.length = 0;
			target.querySelectorAll('button')[i].click();
			flushSync();
			return [...logs];
		};
		assert.deepEqual(run(0), ['value NaN', 'nan NaN']);
		assert.deepEqual(run(1), ['value 1']);
		assert.deepEqual(run(2), ['right', 'value 2', 'none 2']);
	}
});
