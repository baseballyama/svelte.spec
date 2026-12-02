import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.call', 'use.destroy', 'use.update'],
	description: 'When a key block re-creates its content, the action of the old element is destroyed and the action is called for the new element; update is not called on the old element',
	kind: 'runtime',
	html: '<button>next</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['called', 0], ['destroy', 0], ['called', 1]]);
	}
});
