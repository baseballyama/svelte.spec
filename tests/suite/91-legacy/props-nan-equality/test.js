import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.equality'],
	description: 'A prop that changes from NaN to NaN or to an equal string is not considered changed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [['v', NaN], ['v', 'x']]);
		const [same, other] = target.querySelectorAll('button');
		same.click();
		flushSync();
		assert.deepEqual(logs, [['v', NaN], ['v', 'x']]);
		other.click();
		flushSync();
		assert.deepEqual(logs, [['v', NaN], ['v', 'x'], ['v', 1]]);
	}
});
