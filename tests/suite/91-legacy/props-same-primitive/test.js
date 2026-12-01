import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.equality'],
	description: 'A prop whose new value is an equal primitive is not considered changed',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['v', 2]]);
	}
});
