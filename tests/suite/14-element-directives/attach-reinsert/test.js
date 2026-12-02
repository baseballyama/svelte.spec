import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.call', 'attach.cleanup'],
	description: 'When an element is removed and created again, the attachment of the old element is cleaned up and the attachment is called again for the new one',
	kind: 'runtime',
	html: '<button>toggle</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.deepEqual(logs, [['attach', 1, true], ['cleanup', 1], ['attach', 2, true]]);
	}
});
