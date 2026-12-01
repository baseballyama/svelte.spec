import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.syntax', 'legacy.on.early.value'],
	description: 'A quoted value consisting of a single expression tag is the handler expression',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['quoted']);
	}
});
