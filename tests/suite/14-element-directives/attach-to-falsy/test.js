import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.to-falsy"],
	description: "When the attachment expression becomes falsy the attachment is cleaned up; when it becomes a function again it is called",
	kind: 'runtime',
	html: '<button>toggle</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['attach', 'cleanup']);
		button.click();
		flushSync();
		assert.deepEqual(logs, ['attach', 'cleanup', 'attach']);
	}
});
