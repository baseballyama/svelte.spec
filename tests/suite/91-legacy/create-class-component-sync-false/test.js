import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.create-class-component-sync'],
	description: 'With sync: false, createClassComponent does not flush before returning (proposed expected failure: the reference flushes unless a custom element host is given)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['returned', 'child mounted', 'flushed']);
	}
});
