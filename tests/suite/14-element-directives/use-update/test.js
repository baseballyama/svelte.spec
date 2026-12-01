import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.update"],
	description: "update is called with the new parameter value when it changes, as a method of the returned object, and not on mount",
	kind: 'runtime',
	html: '<button>inc</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		const button = target.querySelector('button');
		assert.deepEqual(logs, [['called', 0]]);
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.deepEqual(logs, [['called', 0], ['update', 10, true, 1], ['update', 20, true, 1]]);
	}
});
