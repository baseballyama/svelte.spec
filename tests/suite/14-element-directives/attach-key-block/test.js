import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.call', 'attach.cleanup', 'attach.tracking'],
	description: 'When a key block re-creates its content, the attachment of the old element is cleaned up and the attachment is called for the new element',
	kind: 'runtime',
	html: '<button>next</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		const first = target.querySelector('div');
		target.querySelector('button').click();
		flushSync();
		assert.notEqual(target.querySelector('div'), first);
		assert.deepEqual(logs, [['attach', 0], ['cleanup', 0], ['attach', 1]]);
	}
});
