import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.legacy', 'attach.same', 'attach.cleanup'],
	description: 'In legacy mode, mutating the object whose method is the attachment re-evaluates the expression to the same function, which neither cleans up nor re-runs the attachment',
	kind: 'runtime',
	html: '<button>0</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, ['up']);
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['up']);
		button.click();
		flushSync();
		assert.deepEqual(logs, ['up', 'down']);
	}
});
