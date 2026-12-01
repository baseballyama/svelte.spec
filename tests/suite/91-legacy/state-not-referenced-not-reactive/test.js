import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.classification'],
	description: 'A top-level let that is not referenced in the template or in a reactive statement is not state: assigning it causes no update',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		const [bump, shown] = target.querySelectorAll('button');
		bump.click();
		flushSync();
		assert.deepEqual(logs, []);
		shown.click();
		flushSync();
		assert.deepEqual(logs, ['update']);
	}
});
